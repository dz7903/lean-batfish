import experiments.fattree.runs.trial.Inv

/-!
# The converges-before graph

Predicates (`Q`):

* `conn`: the router's main RIB resolves the address of every BGP neighbor (its connected
  routes); a CB-root at every router;
* `mainc`: `edge0_0`'s main RIB has its connected route for the destination; a CB-root;
* `sel`: the router selects a BGP route for the destination that it sends on (active in its
  main RIB, or its own), within what its links deliver (`Recv`). A CB-root at `edge0_0`, which
  originates it, and a CB-edge over every link along which the destination spreads (`deliverB`):
  `edge0_0` to the aggregation routers of pod 0, to the cores, to the aggregation routers of the
  other pods, to the edge routers.
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP
open IndexedCBGraph

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

inductive Ix | conn | mainc | sel
  deriving DecidableEq, Hashable, Repr

/-- A selected route the router sends on. -/
def SelOk (y : Route) (x : RouterState) : Prop :=
  (Rib.ofRoutes x.main).isActive y = true ∨ (y.bgp.map (·.receivedFrom)) = some .self

def Q (v : Fin network.size) : Ix → RouterState → Prop
  | .conn, x => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .mainc, x => ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.bgp = none ∧ y.generated = false ∧
      y.protocol = .connected
  | .sel, x => ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ SelOk y x ∧ Recv (roleAt v.val) y

def e00 : Fin network.size := ⟨1200, e00_fin⟩

def roots : List (Root network.size Ix) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  [{ router := e00, concl := .mainc }, { router := e00, own := [.mainc], concl := .sel }]

def edgesOf (v : Fin network.size) : List (Edge network.size Ix) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ l.sender ≠ v.val ∧
        deliverB (roleAt l.sender, roleAt v.val, false) = true then
      some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
    else none

def edges : List (Edge network.size Ix) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Ix} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧ e.src.val ≠ e.dst.val ∧
      deliverB (roleAt e.src.val, roleAt e.dst.val, false) = true ∧ e.prem = .sel ∧
      e.own = [.conn] ∧ e.concl = .sel := by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  split at hle
  · rename_i h
    cases hle
    exact ⟨l, Array.mem_toList_iff.mp hl, rfl, h.2.1, h.2.2, rfl, rfl, rfl⟩
  · cases hle

/-! ## One update -/

theorem update_parts (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st := update_ok network stepOk v Y #[] (by simp)

theorem fwd_of_main {st : RouterState} (h : AllFwd st) {y : Route} (hy : y ∈ st.main) :
    y.nonForwarding = false := (AllFwd.tables h).1 y hy

/-- `conn`: the connected routes resolve the neighbors' addresses. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y #[]) := by
  have hinv := inv_update v Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_parts v Y
  rw [heq] at hinv ⊢
  intro l hl
  obtain ⟨-, -, -, -, c, hc, hcr, hcf, hcn⟩ := links_ok v hl
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have key : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]
    apply mainRib_nonempty
    refine ⟨c, ?_, rfl, hcr⟩
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  obtain ⟨y, hym, hyn⟩ := key
  have hyf := fwd_of_main hinv.2 hym
  rw [hmain] at hym ⊢
  exact resolvable_mainRib hym hyf c.network.len.isLt (by rw [hyn]; exact hcn)

/-- `mainc`: `edge0_0`'s connected route for the destination. -/
theorem mainc_update (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) :
    Q e00 .mainc (network.system.update e00 Y #[]) := by
  have hinv := inv_update e00 Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_parts e00 Y
  rw [heq] at hinv ⊢
  have hrole : roleAt e00.val = .e00 := (role_e00 1200 e00_fin).mpr rfl
  have hb := (routerOk_parts e00).2.1
  rw [index_eq e00, hrole] at hb
  simp only [bne_self_eq_false, Bool.false_or, Array.any_eq_true', Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨c, hc, hcd, hcr⟩ := hb
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have key : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]
    apply mainRib_nonempty
    refine ⟨c, ?_, rfl, hcr⟩
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  obtain ⟨y, hym, hyn⟩ := key
  have hfit := (Every.ofKeepsP hinv.1).1 y hym (show blk y.network = true by
    rw [hyn, hcd]; simp [blk])
  have hfit' : Iface .e00 y := by
    have : P e00.val y = Iface (roleAt e00.val) y := rfl
    rw [this, hrole] at hfit; exact hfit
  obtain ⟨hg, (⟨hbn, hpr⟩ | ⟨a, -, -, hnr, -⟩)⟩ := hfit'
  · exact ⟨y, hym, hyn.trans hcd, hbn, hg, hpr⟩
  · rw [hmain] at hym; rw [nonRouting_of_mainRib hym] at hnr; cases hnr

/-- A route redistributed from the old main RIB is among the candidates, up to its source. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]))
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route}
    (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs0⟩ := collect_each horig hmem
  have hzs := hzs0
  simp only [hpol] at hzs
  have hz' : z ∈ zs := collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem hzs0 hz'
  obtain ⟨y, hy, hyn⟩ := localBest_network p originated hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hyn⟩

set_option maxRecDepth 100000 in
theorem pol_some : (NameMap.find? snapshot.configs[1200]!.routingPolicies redistName).isSome = true := by
  native_decide

theorem role_e00' : roleAt e00.val = .e00 := (role_e00 1200 e00_fin).mpr rfl

theorem states_index (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [index_eq v, states_fin]

theorem mem_orig {c : Configuration} {p : BgpProcess} (h : c.exportBgpFromBgpRib = true) :
    (p.redistributionPolicy, OriginMechanism.redistribute) ∈ bgpOrigination c p := by
  simp [bgpOrigination, h]

/-- `sel` at `edge0_0`: it originates its route for the destination and selects it. -/
theorem sel_root (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : Q e00 .mainc (Y e00)) : Q e00 .sel (network.system.update e00 Y #[]) := by
  have hinv := inv_update e00 Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_parts e00 Y
  rw [heq] at hinv ⊢
  obtain ⟨y0, hy0, hy0n, hy0b, hy0g, hy0p⟩ := hown
  obtain ⟨_, _, _, _, -, -, hbs, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, hagg, -, he00⟩ := bgp_some e00
  obtain ⟨hrn, -, hid⟩ := he00 role_e00'
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [states_index] at hcands
  have hparts := routerOk_parts e00
  have hexp := hparts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcfg := cfg_v1200 e00 rfl
  -- The redistribution of the connected route.
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp pol_some
  have ht : Triple (Bgp.redistribute snapshot.configs[1200]! p
      (NameMap.find? snapshot.configs[1200]!.routingPolicies redistName).get! .redistribute y0)
      True (fun o => ∃ z, o = some z ∧ Recv .e00 z) (fun _ => False) :=
    redist_vc p hid y0 hy0n hy0b hy0g hy0p
  rw [hpol] at ht
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  rw [← hcfg] at ho hpol
  have hmem : (some redistName, OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[e00].config p := hrn ▸ mem_orig hexp
  unfold bgpOrigination at hmem
  have hpol2 : (some redistName).bind network.routers[e00].config.routingPolicies.find? = some pol := by
    rw [Option.bind_some]; exact hpol
  obtain ⟨c, hc, hcn⟩ := cands_originated hcands hmem hpol2 hy0 ho
  have hzn : z.network = FatTree.dst := (Reasoning.redistribute_network ho).trans hy0n
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main)
      (Y e00).bgp cands).2 := by
    rw [states_index] at hsel
    exact congrArg Prod.snd hsel
  -- Every candidate is `edge0_0`'s own route.
  have hfits := bgpCandidates_fits (block := blk) (Q := Recv .e00) (Pold := P e00.val) (Pk := P)
    (M := fun _ _ => False) hcands hparts.2.2.2.2.2.2.2.2.2.2.1 hagg
    (by
      intro name mech hmem pol' hpol' x hx hin
      have hx' : Iface .e00 x := by simpa [P, role_e00'] using hx
      obtain ⟨hg, (⟨hbn', hpr⟩ | hB)⟩ := hx'
      · exact orig_e00 e00 role_e00' p hp name mech hmem pol' hpol' x hin hg hbn' hpr
      · intro y hy _
        rw [redistribute_bgp (ifB_isBgp hg hB)] at hy; cases hy)
    (by
      intro ip s hs
      have hext := hparts.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [Array.isEmpty_iff] at hext
      rw [hext] at hs; simp at hs)
    (fun l hl _ _ => (links_ok e00 hl).2.2.1)
    (fun l hl _ _ => (links_ok e00 hl).2.2.2.1)
    (by
      intro l hl k hk x hx hin
      have := send_recv e00 l hl k hk x hx hin
      rwa [role_e00'] at this)
    (by
      exact (Every.ofKeepsP (hY e00).1).1)
    (by simp)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).1)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).2.2.1)
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbR : Recv .e00 b := hfits b hbc (show blk b.network = true by
    rw [hbn, hcn, hzn]; simp [blk])
  refine ⟨b, by rw [hbest]; exact hb, hbn.trans (hcn.trans hzn), ?_, by rw [role_e00']; exact hbR⟩
  obtain ⟨-, a, ha, -, -, -, -, hself, -⟩ := hbR
  exact Or.inr (by simp [ha, hself])

theorem deliver_dst_ne {s r : Role} (h : deliverB (s, r, false) = true) : r ≠ .e00 := by
  intro hr; subst hr; cases s <;> simp [deliverB] at h

theorem iface_nonRouting {r : Role} (hr : r ≠ .e00) {b : Route} (h : Iface r b) :
    b.nonRouting = false := by
  cases r <;> simp only [Iface, IfR, IfRE] at h
  all_goals first | exact absurd rfl hr | exact h.elim | exact h.2.1

theorem recv_of_iface {r : Role} (hr : r ≠ .e00) {b : Route} (h : Iface r b) : Recv r b := by
  cases r <;> first | exact absurd rfl hr | exact h

/-- A CB-edge: router `v` hears the destination over a link along which it spreads. -/
theorem edge_upd {e : Edge network.size Ix} (he : e ∈ edges) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Q e.src .sel (Y e.src)) (hown : Q e.dst .conn (Y e.dst)) :
    Q e.dst .sel (network.system.update e.dst Y #[]) := by
  obtain ⟨l, hl, hls, -, hdel, -, -, -⟩ := mem_edges he
  have hinv := inv_update e.dst Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_parts e.dst Y
  rw [heq] at hinv ⊢
  have hrv : roleAt e.dst.val ≠ .e00 := deliver_dst_ne hdel
  -- What `u` selects, and what it sends `v`.
  obtain ⟨y, hy, hyn, hyok, hyR⟩ := hsrc
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [hls]; exact (Array.getElem?_eq_getElem e.src.isLt).trans rfl
  have hyfit : P e.src.val y := (Every.ofKeepsP (hY e.src).1).2.2.1 y hy (show blk y.network = true by
    rw [hyn]; simp [blk])
  have hpre : PreOf (roleAt l.sender, roleAt e.dst.val, false) y := by
    rw [hls]
    have hx' : Iface (roleAt e.src.val) y := hyfit
    revert hx' hyR
    cases roleAt e.src.val with
    | e00 => intro h _; exact h
    | _ => intro _ h; exact h
  have ht := link_vc e.dst hl hk false (Or.inl rfl) y hyn hpre
  -- delivery
  have ht' : Triple (transfer network.routers[e.src].config network.routers[e.dst].config l.session y)
      True (fun o => ∃ z, o = some z ∧ (z.nextHop = .ip l.session.remoteIp ∧
        z.network = FatTree.dst)) (fun _ => False) := by
    refine triple_weaken' ht (fun o ho => ?_) (fun s hs => ?_)
    · unfold PostOf at ho
      rw [hls, hdel] at ho
      obtain ⟨z, hz, h1, h2, -⟩ := ho
      exact ⟨z, hz, h1, h2⟩
    · unfold ErrOf at hs
      rw [hls, hdel] at hs
      cases hs
  obtain ⟨e', he', z, hz, hznh, hzn⟩ := through_of_triple ht'
  -- `v`'s update.
  obtain ⟨_, _, _, _, -, -, hbs, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨p, hp, -, hmp, -⟩ := bgp_some e.dst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [states_index] at hcands
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hstu : network.states Y l.sender = Y e.src := by rw [hls]; exact states_fin Y e.src
  have hxs' := hxs
  rw [hstu] at hxs'
  obtain ⟨pu, hpu, -, -, -⟩ := bgp_some e.src
  have hexpu := (routerOk_parts e.src).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he'mem : e' ∈ xs := exports_mem' hxs' hpu (links_ok e.dst hl).2.2.1 hy
    (by rcases hyok with h | h; exact Or.inl h; exact Or.inr ⟨hexpu, h⟩) he'
  have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown l hl]
  obtain ⟨y', hy', hk'⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e' he'mem z hz hres
  have hy'n : y'.network = FatTree.dst := (congrArg Prod.fst hk').trans hzn
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e.dst).main) (old := (Y e.dst).bgp) hy'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e.dst).main)
      (Y e.dst).bgp cands).2 := by
    rw [states_index] at hsel
    exact congrArg Prod.snd hsel
  rw [← hbest] at hb
  have hbd : b.network = FatTree.dst := hbn.trans hy'n
  have hbI : Iface (roleAt e.dst.val) b := (Every.ofKeepsP hinv.1).2.2.1 b hb (show blk b.network = true by
    rw [hbd]; simp [blk])
  -- The main RIB: what it offers in the block is the BGP RIB's best paths.
  have hbase : network.routers[e.dst].base.all (outsideB blk ·.network) = true := by
    have h3 := (routerOk_parts e.dst).2.2.1
    rw [index_eq e.dst] at h3
    simpa [hrv] using h3
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (M := M) hst (blockRouterP e.dst) hbase
    (by rw [index_eq e.dst, states_fin]; exact (hY e.dst).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hoff : b ∈ others ++ st.bgpBest.filter (!·.nonRouting) :=
    Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [iface_nonRouting hrv hbI]⟩)
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty ⟨b, hoff, rfl, iface_nonRouting hrv hbI⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy2) with h | h
    · exact absurd (show blk y2.network = true by rw [hy2n, hbd]; simp [blk]) (hoth y2 h)
    · exact (Array.mem_filter.mp h).1
  have hy2d : y2.network = FatTree.dst := hy2n.trans hbd
  have hy2I : Iface (roleAt e.dst.val) y2 := (Every.ofKeepsP hinv.1).2.2.1 y2 hy2b
    (show blk y2.network = true by rw [hy2d]; simp [blk])
  refine ⟨y2, hy2b, hy2d, Or.inl ?_, recv_of_iface hrv hy2I⟩
  rw [hmain]
  exact isActive_mainRib hy2

end FatTree.Guarded.K40.Sol
