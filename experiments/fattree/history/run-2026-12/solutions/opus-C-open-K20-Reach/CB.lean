import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Live

/-!
# The converges-before graph

Two predicates per router (`Idx`):

* `conn`: the router's main RIB has its connected routes, so the addresses of its BGP
  neighbors resolve, and (at `edge0_0`) it holds its connected route for the destination.
  A CB-root at every router: any update gives it.
* `sel`: the router selects, for the destination, a route of its interface that it sends to
  its neighbors (active in its main RIB, or originated by itself).
  A CB-root at `edge0_0` (from `conn`: it originates the destination from its connected
  route), and a CB-edge over every link that delivers the destination (`delivers`): from
  `edge0_0` to the aggregation routers of pod 0, from those to the cores and to the other edge
  routers of pod 0, from the cores to the aggregation routers of the other pods, and from those
  to their edge routers.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  IndexedCBGraph Std.WP

set_option maxRecDepth 1000000

attribute [local irreducible] network snapshot

inductive Idx where
  | conn | sel
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x =>
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    ∀ c ∈ network.routers[v].base, blk c.network = true → c ∈ x.main
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ Pin (kindAt v.val) r ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := ⟨e00, e00_lt⟩, own := [.conn], concl := .sel }]

/-- The CB-edges of router `v`: one over each link that delivers the destination. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if delivers (kindOf (hostAt l.sender)) (kindOf (hostAt v.val)) (hostAt v.val) then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edges : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      delivers (kindOf (hostAt l.sender)) (kindOf (hostAt v.val)) (hostAt v.val) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  simp only [edgesOf, List.mem_filterMap] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hd, (Option.some.inj he).symm⟩
    · cases he
  · cases he

/-! ## The roots -/

theorem mem_offered {r : Router} {c : Route} {a b d e f : Array Route} (hc : c ∈ r.base) :
    c ∈ r.base ++ a ++ b ++ d ++ e ++ f := by
  simp [hc]

theorem root_conn (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Open network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y x (input_ok hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hbase : ∀ c ∈ network.routers[v].base, c.nonRouting = false → c.admin = 0 →
      c.metric = 0 → c ∈ st.main := fun c hc h1 h2 h3 => by
    rw [hmain]
    refine mem_mainRib_min ?_ h1 h2 h3
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  constructor
  · intro l hl
    obtain ⟨c, hc, hcov⟩ := (linkOf v l hl).2.2.2.2
    simp only [coversB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcov
    obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hcov
    have hcm := hbase c hc hnr ha hm
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm hnf c.network.len.isLt hnet
  · intro c hc hb
    obtain ⟨_, _, _, _, ha, hm, hnr⟩ := baseFacts v c hc hb
    exact hbase c hc hnr ha hm

/-- What a router's update selects comes from the candidates of its BGP RIB. -/
theorem step_cands (v : Fin network.size) (Y : network.system.States) (x : Input)
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ p, network.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hmp⟩ := bgpOf v
  simp only [Fin.getElem_fin] at hp
  have hs : network.states Y v.val = Y v := states_at network Y v
  rw [idx v, hs] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, hmp, cands, hc, ?_⟩
  rw [← hres]

/-- The root at `edge0_0`: it originates the destination from its connected route. -/
theorem root_sel (Y : network.system.States) (x : Input) (hx : Open network ⟨e00, e00_lt⟩ x)
    (hY : ∀ w, Inv w (Y w)) (hQ : Q ⟨e00, e00_lt⟩ .conn (Y ⟨e00, e00_lt⟩)) :
    Q ⟨e00, e00_lt⟩ .sel (network.system.update ⟨e00, e00_lt⟩ Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok ⟨e00, e00_lt⟩ Y x (input_ok hx)
  rw [hupd]
  obtain ⟨p, hp, hmp, cands, hcands, hbest⟩ := step_cands ⟨e00, e00_lt⟩ Y x hst
  have hrr : network.routers[(⟨e00, e00_lt⟩ : Fin network.size)] = network.routers[e00]! :=
    (getR ⟨e00, e00_lt⟩).symm
  have hk : kindAt (⟨e00, e00_lt⟩ : Fin network.size).val = .e00 := kind_e00
  -- Every candidate is a route `edge0_0` originated.
  have hfits : Every (FitsP blk OwnE00) cands := by
    refine bgpCandidates_fits (Pold := P e00) (Pk := P) (M := M e00) hcands ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ((Every.ofKeepsP (hY ⟨e00, e00_lt⟩)).1) (fun _ _ _ => trivial)
      (fun l _ => (Every.ofKeepsP (states_keeps Y hY l.sender)).1)
      (fun l _ => (Every.ofKeepsP (states_keeps Y hY l.sender)).2.2.1)
    · have := (procs ⟨e00, e00_lt⟩).2.2.2.2.2.2.2.1
      simp only [Fin.getElem_fin] at this
      simp [this]
    · obtain ⟨p', hp', hagg, _⟩ := bgpOf ⟨e00, e00_lt⟩
      rw [hp] at hp'; cases hp'
      simp [hagg]
    · intro name mech hnm pol hpol y hy hin
      have := origination_pin ⟨e00, e00_lt⟩ p hp name mech hnm pol hpol y
        (by rw [idx]; exact hy) hin
      rw [hk] at this
      exact this
    · intro ip s hs y hy hin
      exact ext_ok ⟨e00, e00_lt⟩ OwnE00 ip s hs y trivial hin
    · intro l hl _ _
      exact (linkOf ⟨e00, e00_lt⟩ l hl).2.2.1
    · intro l hl _ _
      simp [(linkOf ⟨e00, e00_lt⟩ l hl).2.2.2.1]
    · intro l hl k hk' y hy hin
      have := send_pin ⟨e00, e00_lt⟩ l hl k hk' y hy hin
      rw [hk] at this
      exact this
  -- `edge0_0` originates a route for the destination from its connected route.
  obtain ⟨c, hc, hcn⟩ : ∃ c ∈ network.routers[(⟨e00, e00_lt⟩ : Fin network.size)].base,
      c.network = dst := by
    have := e00_base
    rw [← hrr] at this
    obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp this
    exact ⟨c, hc, by simpa using h⟩
  have hcb : blk c.network = true := by simp [blk, hcn]
  obtain ⟨_, hcbgp, hcpr, hcg, -, -, -⟩ := baseFacts ⟨e00, e00_lt⟩ c hc hcb
  have hcm : c ∈ (Y ⟨e00, e00_lt⟩).main := hQ.2 c hc hcb
  obtain ⟨p0, hp0, hrid, hadm, hred, hind, hexp, hfind⟩ := e00Facts
  have hpp : p0 = p := by
    rw [hrr] at hp; exact Option.some.inj (hp0.symm.trans hp)
  subst hpp
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hfind
  have hcfg : network.routers[(⟨e00, e00_lt⟩ : Fin network.size)].config = snapshot.configs[300]! := by
    rw [cfg ⟨e00, e00_lt⟩, configAt_eq]; rfl
  have ht := redistE00 p0 hrid hadm c hcn hcbgp hcpr hcg
  have hpolget : ((snapshot.configs[300]!).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~").get! = pol := by
    rw [show (300 : Nat) = e00 from rfl, hpol]; rfl
  rw [hpolget] at ht
  obtain ⟨o, ho, z0, rfl, hz0⟩ := of_triple_ok ht
  -- The route is among the candidates.
  have hcands0 := hcands
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  obtain ⟨_, _, hcands⟩ := bind_ok hcands
  simp only [pure, Except.pure, Except.ok.injEq] at hcands
  have hexp' : network.routers[(⟨e00, e00_lt⟩ : Fin network.size)].config.exportBgpFromBgpRib
      = true := by rw [hrr]; exact hexp
  have hmemP : (p0.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if network.routers[(⟨e00, e00_lt⟩ : Fin network.size)].config.exportBgpFromBgpRib then
        [(p0.redistributionPolicy, OriginMechanism.redistribute),
          (p0.independentNetworkPolicy, .network)]
      else [(p0.redistributionPolicy, .redistribute)]) := by
    rw [hexp']; simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmemP
  have hz0zs : z0 ∈ zs := by
    have hpol300 : (snapshot.configs[300]!).routingPolicies.find?
        "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := hpol
    simp only [hred, Option.bind_some, hcfg, hpol300] at hzs
    refine collect_mem hzs (x := c) (zs := #[z0]) (Array.mem_toList_iff.mpr hcm) ?_ (by simp)
    simp [ho, bind, Except.bind, pure, Except.pure]
  have hz0o := collect_mem horig hmemP hzs hz0zs
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p0 hz0o
  obtain ⟨y, hy, hyk⟩ : ∃ y ∈ cands, sourceKey y = sourceKey y1 := by
    rw [← hcands]
    exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  have hyn : y.network = dst := by
    have h1 : y.network = y1.network := by
      have := congrArg Prod.fst hyk
      simpa [sourceKey] using this
    rw [h1, hy1n, Reasoning.redistribute_network ho, hcn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (Y ⟨e00, e00_lt⟩).main) (old := (Y ⟨e00, e00_lt⟩).bgp) hy
  have hbc := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  have hbd : b.network = dst := by rw [hbn, hyn]
  have hown : OwnE00 b := hfits b hbc (by simp [InBlock, blk, hbd])
  obtain ⟨-, a, ha, -, -, -, hself⟩ := hown
  refine ⟨b, hb, hbd, ?_, Or.inr (by simp [ha, hself])⟩
  rw [hk]
  exact hfits b hbc (by simp [InBlock, blk, hbd])

/-! ## The edges -/

theorem nonRouting_of_pin {k : K} (hk : k ≠ .e00) {w : Route} (h : Pin k w) :
    w.nonRouting = false := by
  cases k
  · exact absurd rfl hk
  all_goals exact h.2.2.1

theorem pin_of_P {v : Fin network.size} (hk : kindAt v.val ≠ .e00) {w : Route}
    (h : P v.val w) : Pin (kindAt v.val) w := by
  unfold P at h
  revert h hk
  cases kindAt v.val
  · intro hk; exact absurd rfl hk
  all_goals intro _ h; exact h

theorem edge_sel (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlt : l.sender < network.size)
    (hdel : delivers (kindOf (hostAt l.sender)) (kindOf (hostAt v.val)) (hostAt v.val) = true)
    (Y : network.system.States) (x : Input) (hx : Open network v x) (hY : ∀ w, Inv w (Y w))
    (hQu : Q ⟨l.sender, hlt⟩ .sel (Y ⟨l.sender, hlt⟩)) (hQv : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y x (input_ok hx)
  have hinvst : Inv v st := hupd ▸ inv_update v Y x hx hY
  rw [hupd]
  obtain ⟨p, hp, hmp, cands, hcands, hbest⟩ := step_cands v Y x hst
  -- The receiver is not `edge0_0`.
  have hdk : kindAt v.val ≠ .e00 := by
    intro h
    change kindOf (hostAt v.val) = .e00 at h
    rw [h] at hdel
    revert hdel
    cases kindOf (hostAt l.sender) <;> simp [delivers]
  have hv : v.val ≠ e00 := fun h => hdk (by rw [h]; exact kind_e00)
  -- The sender's selected route, and what the link makes of it.
  obtain ⟨r, hr, hrn, hrpin, hkeep⟩ := hQu
  have ht := vc_link v hl r hrn hrpin
  have hmode : (lblOf v l).mode = .deliver := by simp [lblOf, hdel]
  have ht' : Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session r)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp ∧
        Pin (kindOf (hostAt v.val)) z) (fun _ => False) := by
    unfold Post Err at ht
    rw [hmode] at ht
    exact ht
  obtain ⟨e, he, z, hz, hznh, hzpin⟩ := through_of_triple ht'
  have hk : network.routers[l.sender]? = some network.routers[(⟨l.sender, hlt⟩ : Fin network.size)] :=
    Array.getElem?_eq_getElem hlt
  have hcu : network.routers[(⟨l.sender, hlt⟩ : Fin network.size)].config =
      configAt snapshot l.sender := cfg ⟨l.sender, hlt⟩
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsu : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_at network Y ⟨l.sender, hlt⟩
  obtain ⟨pu, hpu, -, -⟩ := bgpOf ⟨l.sender, hlt⟩
  have hap := (linkOf v l hl).2.2.1
  have hexpu : network.routers[(⟨l.sender, hlt⟩ : Fin network.size)].config.exportBgpFromBgpRib
      = true := by
    have := bExp_all ⟨l.sender, hlt⟩
    rwa [getR] at this
  have hkeep' : (Rib.ofRoutes (Y ⟨l.sender, hlt⟩).main).isActive r = true ∨
      (network.routers[(⟨l.sender, hlt⟩ : Fin network.size)].config.exportBgpFromBgpRib = true ∧
        (r.bgp.map (·.receivedFrom)) = some .self) := by
    rcases hkeep with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hexpu, h⟩
  have he' : Bgp.exportRoute network.routers[(⟨l.sender, hlt⟩ : Fin network.size)].config
      l.session.reverse r = .ok (some e) := by rw [hcu]; exact he
  have hemem := exports_mem' hxs hpu hap (by rw [hsu]; exact hr) (by rw [hsu]; exact hkeep') he'
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hQv.1 l hl]
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [cfg v]; exact hz
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hemem z hz' hres
  have hyn : y.network = dst := by
    have h1 : y.network = z.network := by
      have := congrArg Prod.fst hyk
      simpa [sourceKey] using this
    rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbP : P v.val b :=
    (Every.ofKeepsP hinvst).2.2.1 b hb (by simp [InBlock, blk, hbn, hyn])
  have hbnr := nonRouting_of_pin hdk (pin_of_P hdk hbP)
  -- What the router's main RIB has for the destination: its selected route.
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (M := M) hst (blockRouter v) (baseOut v hv)
    (by rw [idx v]; exact states_keeps Y hY v) (fun l _ => states_keeps Y hY l.sender)
    (fun l _ => states_keeps Y hY l.sender)
  rw [hp] at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [hexp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'off := mem_mainRib hy'
  rcases Array.mem_append.mp hy'off with ho | hf
  · exact absurd (by simp [InBlock, blk, hy'n, hyn]) (hoth y' ho)
  · have hy'b := (Array.mem_filter.mp hf).1
    have hy'dst : y'.network = dst := by rw [hy'n, hyn]
    refine ⟨y', hy'b, hy'dst,
      pin_of_P hdk ((Every.ofKeepsP hinvst).2.2.1 y' hy'b (by simp [InBlock, blk, hy'dst])),
      Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy'

/-! ## The graph -/

def G : SystemCBGraph network.system (Open network) Idx {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edges he
    intro heq
    exact (linkOf v l hl).2.1 (congrArg Fin.val heq)
  inv_empty _ := keepsBlockP_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact root_conn v Y x hx
    · exact root_sel Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edges he
    exact edge_sel v hl h hd Y x hx hY hsrc (hown .conn (by simp))

/-! ## Connectivity -/

def targets : List (Fin network.size × Idx) := (List.finRange network.size).map (·, .sel)

theorem connected_all : ∀ v : Fin network.size,
    decide ((v, Idx.sel) ∈ closure roots edges 8) = true := by
  native_decide

end FatTree.Open.K20.Sol
