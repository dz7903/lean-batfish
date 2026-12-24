import experiments.fattree.runs.trial.Invariant

/-!
# The converges-before graph

Two converged predicates per router (`Idx`):

* `conn`: its main RIB resolves the addresses of its BGP neighbors (and `edge0_0`'s holds its
  connected route for the destination). A CB-root: every update gives it, from the router's
  connected routes.
* `sel`: it selects a BGP route for the destination that it sends on (`Sel`). A CB-root at
  `edge0_0`, which redistributes its connected route; CB-edges along the links over which
  routes for the destination travel: from `edge0_0` up to the aggregation routers of pod 0,
  to the cores, down to the aggregation routers of the other pods and to the edge routers.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Smt LeanBatfish.Staged
  LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Std.WP

inductive Idx
  | conn | sel
  deriving DecidableEq, Repr

/-- Router `v`'s main RIB resolves the addresses of its BGP neighbors; `edge0_0`'s holds its
connected route for the destination. -/
def Conn (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (v.val = 12 → ∃ c ∈ x.main, c.network = dstP ∧ c.bgp = none ∧ c.generated = false ∧
    c.protocol = .connected)

/-- The router selects a BGP route for the destination that it sends on: one it originated,
or one active in its main RIB. -/
def Sel (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = dstP ∧ r.bgp.isSome = true ∧
    (r.bgp.map (·.receivedFrom) = some .self ∨ (Rib.ofRoutes x.main).isActive r = true)

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn => Conn v
  | .sel => Sel

def v12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := v12, own := [.conn], concl := .sel }]

def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v => (List.finRange network.size).filterMap fun u =>
    if delivers (roleOf u.val) (roleOf v.val) && network.routers[v].bgpLinks.any (·.sender == u.val)
    then some { src := u, prem := .sel, dst := v, own := [.conn], concl := .sel } else none

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel ∧
      delivers (roleOf e.src.val) (roleOf e.dst.val) = true ∧
      ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Array.any_eq_true',
    beq_iff_eq] at he
  obtain ⟨v, u, ⟨hd, l, hl, hs⟩, rfl⟩ := he
  exact ⟨rfl, rfl, rfl, hd, l, hl, hs⟩

theorem delivers_ne {ρ σ : Role} (h : delivers ρ σ = true) : ρ ≠ σ := by
  rintro rfl; cases ρ <;> simp [delivers] at h

theorem delivers_e00 {ρ σ : Role} (h : delivers ρ σ = true) : σ ≠ .e00 := by
  rintro rfl; cases ρ <;> simp [delivers] at h

theorem J_nonRouting {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (h : J ρ x) : x.nonRouting = false := by
  cases ρ
  · exact absurd rfl hρ
  all_goals (obtain ⟨a, _, _, hn, _⟩ := h; exact hn)

/-! ## One update -/

/-- What an update of router `v` that succeeds is made of. -/
theorem step_parts' {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (h : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
        cands ∧
      st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have f := rf v
  obtain ⟨p, hp, -, hmp⟩ := f.bgp
  obtain ⟨hb, hmain⟩ := step_struct h f.ospf f.isis f.statics f.gens hp hmp
  rw [f.index, states_eq] at hb
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hb
  exact ⟨p, cands, hp, hc, heq, hmain⟩

/-- The routing routes among the candidates are learned, with a distance of at least 1. -/
theorem cands_admin {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {p : BgpProcess} {cands : Array Route} (hp : network.routers[v].bgp = some p)
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands) :
    ∀ y ∈ cands, y.nonRouting = false → 1 ≤ y.admin := by
  have f := rf v
  obtain ⟨p', hp', hagg, -⟩ := f.bgp
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_admin hc f.keepsAdmin f.anns hagg ?_ ?_
  · intro e he; rw [f.ext] at he; simp at he
  · intro l hl; exact (f.links l hl).2.2.2.2.1

/-- After an update, the main RIB has, for each base route of distance and metric 0, a base
route of its prefix: no learned route has distance 0. -/
theorem min_base {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (h : network.routers[v].step network.routers (network.states Y) x = .ok st)
    {c : Route} (hc : c ∈ network.routers[v].base) (ha : c.admin = 0) (hm : c.metric = 0)
    (hnr : c.nonRouting = false) :
    ∃ y ∈ st.main, y.network = c.network ∧ y ∈ network.routers[v].base ∧
      st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨p, cands, hp, hcands, heq, hmain⟩ := step_parts' h
  have hc' : c ∈ (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)).filter
      (!·.nonRouting) := Array.mem_filter.mpr ⟨Array.mem_append_left _ hc, by simp [hnr]⟩
  obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hc'
  have hy' : y ∈ st.main := by rw [hmain]; exact hy
  refine ⟨y, hy', hyn, ?_, hmain⟩
  have hya : y.admin = 0 := by
    simp only [Rib.mainPreference, Rib.morePreferred, ha, hm, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, Bool.and_eq_false_imp, beq_iff_eq] at hpref
    omega
  have hyr := mem_bestBy hy
  obtain ⟨hyr, hynr⟩ := Array.mem_filter.mp hyr
  rcases Array.mem_append.mp hyr with hb | hb
  · exact hb
  · exfalso
    obtain ⟨hb, -⟩ := Array.mem_filter.mp hb
    have hbc : y ∈ cands := by
      have : st.bgpBest = (selectBgp _ _ _ cands).2 := congrArg Prod.snd heq
      rw [this] at hb
      exact mem_selectBgp (Or.inr hb)
    have := cands_admin hp hcands y hbc (by simpa using hynr)
    omega

/-- The CB-roots `conn`: every update resolves the neighbors' addresses. -/
theorem conn_update {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (h : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Conn v st := by
  have f := rf v
  refine ⟨fun l hl => ?_, fun h12 => ?_⟩
  · obtain ⟨-, -, -, -, -, c, hc, hnet, ha, hm, hnr⟩ := f.links l hl
    obtain ⟨y, hy, hyn, hyb, hmain⟩ := min_base h hc ha hm hnr
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy (f.nonFwd y hyb) (by decide) (hyn.trans hnet)
  · obtain ⟨c, hc, hnet, ha, hm, hnr⟩ := f.dstBase h12
    obtain ⟨y, hy, hyn, hyb, -⟩ := min_base h hc ha hm hnr
    obtain ⟨-, hb, hg, hpr⟩ := f.baseBlk y hyb (by simp [blk, hyn, hnet])
    exact ⟨y, hy, hyn.trans hnet, hb, hg, hpr⟩

end FatTree.Guarded.K4.Proof

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Smt LeanBatfish.Staged
  LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Std.WP

theorem I_J' {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (h : I ρ x) : J ρ x := by
  cases ρ
  · exact absurd rfl hρ
  all_goals (simp only [I] at h; exact h)

theorem inBlock_of {x : Route} (h : x.network = dstP) : InBlock blk x := by
  simp [InBlock, blk, h]

/-- The candidates of router `v`'s BGP RIB are in its BGP interface. -/
theorem cands_fit {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} {cands : Array Route}
    (hp : network.routers[v].bgp = some p)
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands) :
    Every (FitsP blk (J (roleOf v.val))) cands := by
  have f := rf v
  obtain ⟨p', hp', hagg, -⟩ := f.bgp
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := P v.val) (Pk := P) (M := fun _ _ => False) hc
    (by rw [f.anns]; simp) (by simp [hagg]) (origination_ok v p hp) ?_ ?_ ?_ (send_ok v)
    (Every.ofKeepsP (hY v)).1 (by simp [hx]) (fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).2.2.1)
  · intro ip s h; rw [f.ext] at h; simp at h
  · intro l hl k _; exact (f.links l hl).1
  · intro l hl k _; simp [(f.links l hl).2.1]

/-- The CB-root of `edge0_0`: with its connected route for the destination in its main RIB, it
selects the route it redistributes. -/
theorem sel_root {Y : Fin network.size → RouterState} {x : Input} (hx : x = #[])
    (hY : ∀ w, Inv w (Y w)) (hown : Conn v12 (Y v12)) {st : RouterState}
    (h : network.routers[v12].step network.routers (network.states Y) x = .ok st) : Sel st := by
  obtain ⟨p, cands, hp, hc, heq, -⟩ := step_parts' h
  have hc0 := hc
  obtain ⟨c, hcm, hcn, hcb, hcg, hcp⟩ := hown.2 rfl
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp redistPolicy_some
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (redist_vc p pol hpol c hcn hcb hcg hcp)
  have hr12 : network.routers[v12] = network.routers[12]! := by
    rw [getElem!_pos network.routers 12 v12.isLt]; rfl
  have hcfg : network.routers[v12].config = snapshot.configs[12]! := by
    rw [hr12]; exact config12
  have horig12 := origination12
  rw [← hr12] at horig12
  simp only [hp, decide_eq_true_eq] at horig12
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, -, hc⟩ := bind_ok hc
  obtain ⟨received, -, hc⟩ := bind_ok hc
  obtain ⟨external, -, hc⟩ := bind_ok hc
  obtain ⟨aggs, -, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hmem : (some redistName, OriginMechanism.redistribute) ∈
      (if network.routers[v12].config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    show _ ∈ bgpOrigination _ _
    rw [horig12]; simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [Option.bind_some] at hzs'
  rw [hcfg, hpol] at hzs'
  simp only at hzs'
  have hz_orig : z ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    refine collect_mem hzs' (x := c) (Array.mem_toList_iff.mpr hcm) (zs := #[z]) ?_ (by simp)
    simp [ho, bind, Except.bind, pure, Except.pure]
  have hzn : z.network = dstP := (redistribute_network ho).trans hcn
  obtain ⟨w, hw, hwn⟩ := localBest_nonempty (p := p) hz_orig
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source (x := w)
    (Array.mem_append_left aggs (Array.mem_append_left _ hw))
  rw [hc] at hy
  have hyn : y.network = dstP := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hwn, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v12).main) (old := (Y v12).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v12).main)
      (Y v12).bgp cands).2 := congrArg Prod.snd heq
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  have hfit := cands_fit hx hY hp hc0 b hbc (inBlock_of (hbn.trans hyn))
  obtain ⟨a, ha, -, hrf, -⟩ := hfit
  exact ⟨b, hb, hbn.trans hyn, by simp [ha], Or.inl (by simp [ha, hrf])⟩

/-- A CB-edge: once the sender selects a route for the destination that it sends on, and the
receiver resolves its neighbors' addresses, an update of the receiver selects one. -/
theorem sel_edge {u v : Fin network.size} (hd : delivers (roleOf u.val) (roleOf v.val) = true)
    {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) (hlu : l.sender = u.val)
    {Y : Fin network.size → RouterState} {x : Input} (hx : x = #[]) (hY : ∀ w, Inv w (Y w))
    (hsrc : Sel (Y u)) (hown : Conn v (Y v)) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) x = .ok st) : Sel st := by
  have f := rf v
  have fu := rf u
  obtain ⟨p, cands, hp, hc, heq, hmain⟩ := step_parts' h
  obtain ⟨r, hr, hrn, hrb, hkeep⟩ := hsrc
  have hrI : P u.val r := (Every.ofKeepsP (hY u)).2.2.1 r hr (inBlock_of hrn)
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hrb
  have hrJ : J (roleOf l.sender) r := by rw [hlu]; exact I_J hrI ha
  have hvc := links_vc _ (mem_links_deliver v hl (by rw [hlu]; exact hd)) r
    (net_of_blk (inBlock_of hrn)) hrJ
  obtain ⟨e, he, z, hz, hzJ, hznh⟩ := through_of_triple
    (Q := fun z => J (roleOf v.val) z ∧ z.nextHop = .ip l.session.remoteIp) hvc
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hlu]; exact states_eq Y u
  have hxs' := hxs
  rw [hsu] at hxs'
  obtain ⟨pu, hpu, -, -⟩ := fu.bgp
  have he' : Bgp.exportRoute network.routers[u].config l.session.reverse r = .ok (some e) := by
    have : table.cfg l.sender = network.routers[u].config := by
      simp only [table, hlu, getElem!_eq]
    rw [← this]; exact he
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    have : table.cfg v.val = network.routers[v].config := by simp only [table, getElem!_eq]
    rw [← this]; exact hz
  have hemem := exports_mem' hxs' hpu (f.links l hl).1 hr
    (by rcases hkeep with h1 | h2
        · exact Or.inl ⟨fu.exportBgp, h1⟩
        · exact Or.inr h2) he'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z =
      true := by
    rw [f.index, states_eq]
    unfold resolvedIn
    rw [hznh]
    simp [hown.1 l hl]
  rw [f.index, states_eq] at hres
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hemem z hz' hres
  have hzn : z.network = dstP :=
    (importRoute_network hz').1.trans ((exportRoute_network he').1.trans hrn)
  have hyn : y.network = dstP := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hinv := step_inv h hx hY
  have hne := delivers_e00 hd
  have hbJ : J (roleOf v.val) b :=
    I_J' hne ((Every.ofKeepsP hinv).2.2.1 b hb (inBlock_of (hbn.trans hyn)))
  have hbnr := J_nonRouting hne hbJ
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := network.routers[v].base ++
      st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn.trans hyn,
      hbnr⟩
  have hy'm : y' ∈ st.main := by rw [hmain]; exact hy'
  rcases Array.mem_append.mp (mem_mainRib hy') with hyb | hyb
  · exfalso
    obtain ⟨h12, -⟩ := f.baseBlk y' hyb (by simp [blk, hy'n])
    apply hne
    rw [h12]; rfl
  · obtain ⟨hyb, -⟩ := Array.mem_filter.mp hyb
    have hy'J : J (roleOf v.val) y' :=
      I_J' hne ((Every.ofKeepsP hinv).2.2.1 y' hyb (inBlock_of hy'n))
    obtain ⟨a', ha'⟩ := J_bgp hy'J
    refine ⟨y', hyb, hy'n, by simp [ha'], Or.inr ?_⟩
    rw [hmain] at hy'm ⊢
    exact isActive_mainRib hy'm

/-- The CB-graph of the network. -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he hEq
    obtain ⟨-, -, -, hd, -⟩ := mem_edges he
    exact delivers_ne hd (by rw [hEq])
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := by
    intro v Y x hx hY
    obtain ⟨st, hst, heq⟩ := update_eq v Y hx
    rw [heq]
    exact step_inv hst hx hY
  root_update := by
    intro r hr Y x hx hY hown
    obtain ⟨st, hst, heq⟩ := update_eq r.router Y hx
    rw [heq]
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update hst
    · exact sel_root hx hY (hown .conn (by simp)) hst
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨hprem, hownl, hconcl, hd, l, hl, hlu⟩ := mem_edges he
    obtain ⟨st, hst, heq⟩ := update_eq e.dst Y hx
    rw [heq]
    rw [hconcl]
    rw [hprem] at hsrc
    exact sel_edge hd hl hlu hx hY hsrc (hown .conn (by simp [hownl])) hst

/-- The targets: every router selects a route for the destination. -/
def targets : List (Fin network.size × Idx) :=
  (List.finRange network.size).map fun v => (v, .sel)

theorem targets_connected :
    (targets.all fun f => IndexedCBGraph.connected roots edges f.1 f.2) = true := by
  native_decide

end FatTree.Guarded.K4.Proof
