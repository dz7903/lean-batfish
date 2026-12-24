import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph, generic in the network

For a network `N`, the index `o` of the router that originates the destination, and route
lists `U` that pass the checks of `Defs`, a `SystemCBGraph` of `N`'s system, and the
verification conditions of its invariant, roots and edges.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning IndexedCBGraph

section
variable {N : Network} {U : Nat → Array Route}

theorem routerB_of (hall : allB N U = true) (i : Fin N.size) : routerB N U i = true := by
  simp only [allB, Bool.and_eq_true, List.all_eq_true] at hall
  exact hall.2 i (List.mem_finRange i)

theorem stepCheck_of (hall : allB N U = true) : N.stepCheck = true := by
  simp only [allB, Bool.and_eq_true] at hall
  exact hall.1

theorem routerB_parts {i : Fin N.size} (h : routerB N U i = true) :
    N.routers[i].index = i.val ∧ N.blockRouterCheck blk U menu N.routers[i] = true ∧
      fwdRouterB N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) ∧
      ∀ r ∈ U i, blk r.network = true → valleyFreeB N i r = true := by
  simp only [routerB, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', bne_iff_ne,
    ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun r hr hb => ?_⟩
  rcases h5 r hr with h | h
  · rw [hb] at h; cases h
  · exact h

/-- The invariant. -/
def Inv (U : Nat → Array Route) (v : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U v) x ∧ AllFwd x

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

/-- An update with no input from outside: it succeeds and keeps the invariant. -/
theorem upd (hall : allB N U = true) (v : Fin N.size) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv U w (Y w)) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st ∧ Inv U v st := by
  obtain ⟨st, hst, hup⟩ := update_ok N (stepCheck_of hall) v Y #[] (by simp)
  obtain ⟨hidx, hblock, hfwd, -, -⟩ := routerB_parts (routerB_of hall v)
  refine ⟨st, hst, hup, ?_, ?_⟩
  · have := step_block (U := U) (menu := menu) hst hblock
      (by rw [hidx]; exact (states_inv hY v).1) (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [hidx] at this
  · exact step_fwd hst hfwd (fun k => (states_inv hY k).2) (by simp)


/-- The converged predicates. `false`: for the origin, its main RIB has a routing route for the
destination; for the others, the routes of `U v` have next hops that resolve. `true`: a best
path for the destination that the router exports. -/
def Q (N : Network) (U : Nat → Array Route) (o : Fin N.size) (v : Fin N.size) :
    Bool → RouterState → Prop
  | false, x => if v = o then ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.nonRouting = false
      else ∀ z ∈ U v, resolvedIn (Rib.ofRoutes x.main) z = true
  | true, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧
      ((N.routers[v].config.exportBgpFromBgpRib = true ∧
        (r.bgp.map (·.receivedFrom)) = some .self) ∨ (Rib.ofRoutes x.main).isActive r = true)

theorem coversB_sound {pfx : Prefix} {nh : Ip} (h : coversB pfx nh = true) :
    ∃ len : Nat, ∃ hl : len < 33, pfx = Prefix.make nh ⟨len, hl⟩ := by
  simp only [coversB, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨len, _, h⟩ := h
  exact ⟨len.val, len.isLt, h⟩

/-- The connected root of a router other than the origin. -/
theorem conn_root (hall : allB N U = true) (v : Fin N.size) (hc : connB N.routers[v] (U v) = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w)) :
    ∀ z ∈ U v, resolvedIn (Rib.ofRoutes (N.system.update v Y #[]).main) z = true := by
  obtain ⟨st, hst, hup, hinv⟩ := upd hall v hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro z hz
  simp only [connB, Array.all_eq_true'] at hc
  have hcz := hc z hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hcz
    simp only [Bool.or_eq_true, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at hcz
    rcases hcz with h | ⟨b, hb, ⟨hnr, _⟩, hcov⟩
    · simp [h]
    · obtain ⟨len, hl, hnet⟩ := coversB_sound hcov
      have hm := hinv.2.tables.1
      rw [hmain] at hm ⊢
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[v].base ++ _ ++ _ ++ _ ++ _ ++ _)
        (p := b.network) ⟨b, by simp only [Array.mem_append]; left; left; left; left; left; exact hb, rfl, hnr⟩
      have hfwd : y.nonForwarding = false := hm y hy
      rw [resolvable_mainRib hy hfwd hl (hyn.trans hnet)]
      simp
  · rfl

/-- The connected root of the origin. -/
theorem origin_conn_root (hall : allB N U = true) (o : Fin N.size)
    (hb : N.routers[o].base.any (fun b => decide (b.network = FatTree.dst) && !b.nonRouting) = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w)) :
    ∃ y ∈ (N.system.update o Y #[]).main, y.network = FatTree.dst ∧ y.nonRouting = false := by
  obtain ⟨st, hst, hup, hinv⟩ := upd hall o hY
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  simp only [Array.any_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hb
  obtain ⟨b, hb, hbn, hnr⟩ := hb
  rw [hmain]
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[o].base ++ _ ++ _ ++ _ ++ _ ++ _)
    (p := FatTree.dst) ⟨b, by simp only [Array.mem_append]; left; left; left; left; left; exact hb, hbn, hnr⟩
  exact ⟨y, hy, hyn, mainRib_nonRouting hy⟩


theorem inBlock_dst {r : Route} (h : r.network = FatTree.dst) : blk r.network = true := by
  simp [blk, h]

/-- The parts of `originB`. -/
theorem originB_parts {o : Fin N.size} (h : originB N U o = true) :
    N.routers[o].base.any (fun b => decide (b.network = FatTree.dst) && !b.nonRouting) = true ∧
    N.routers[o].announcements = #[] ∧ N.routers[o].config.exportBgpFromBgpRib = true ∧
    (∃ p, N.routers[o].bgp = some p ∧ p.aggregates = #[] ∧
      ∃ pol, p.redistributionPolicy.bind N.routers[o].config.routingPolicies.find? = some pol ∧
        ∀ y ∈ U o, blk y.network = true → y.nonRouting = false →
          ∃ L, Bgp.redistribute N.routers[o].config p pol .redistribute y = .ok (some L)) ∧
    (∀ y ∈ U o, blk y.network = true → y.nonRouting = true →
      y.bgp.isSome = true ∧ (y.bgp.map (·.receivedFrom)) = some .self) ∧
    (∀ l ∈ N.routers[o].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
      inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse N.routers[o].config l.session)
        = true) := by
  simp only [originB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, by simpa using h2, h3, ?_, ?_, ?_⟩
  · split at h4
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at h4
      refine ⟨p, hp, h4.1, ?_⟩
      split at h4
      · rename_i pol hpol
        refine ⟨pol, hpol, fun y hy hb hnr => ?_⟩
        have := h4.2
        simp only [Array.all_eq_true'] at this
        have := this y hy
        rw [hb, hnr] at this
        simp only [Bool.not_true, Bool.false_or] at this
        split at this
        · rename_i L hL; exact ⟨L, hL⟩
        · cases this
      · simp at h4
    · cases h4
  · intro y hy hb hnr
    simp only [Array.all_eq_true'] at h5
    have := h5 y hy
    rw [hb, hnr] at this
    simpa using this
  · intro l hl k hk
    simp only [Array.all_eq_true'] at h6
    have := h6 l hl
    rw [hk] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at this
    exact ⟨this.1.1, fun g hg => this.1.2 g hg, this.2⟩

/-- What the origin's BGP RIB takes for the destination is only what it originates. -/
theorem origin_cands_nonRouting {o : Fin N.size} (hor : originB N U o = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w)) {p : BgpProcess}
    (hp : N.routers[o].bgp = some p) {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[o].bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands)
    {b : Route} (hb : b ∈ cands) (hbn : b.network = FatTree.dst) : b.nonRouting = true := by
  obtain ⟨_, hann, _, ⟨p', hp', hagg, _⟩, _, hlinks⟩ := originB_parts hor
  rw [hp] at hp'; cases hp'
  rcases bgpCandidates_from hc hb with
    ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ |
      ⟨ys, hys, hb'⟩
  · exact redistribute_nonRouting hx
  · rw [hann] at ha; simp at ha
  · obtain ⟨hadd, hgen, hU⟩ := hlinks l hl k hk
    have := received_fits (U := #[]) hxs (states_inv hY l.sender).1 hadd hgen hU hx himp
      (inBlock_dst hbn)
    simp at this
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hb'
    rw [hagg] at ha; simp at ha


/-- The route root of the origin: from a routing route for the destination in its main RIB, it
originates a BGP route and selects a route it originated. -/
theorem origin_route_root (hall : allB N U = true) {o : Fin N.size} (hor : originB N U o = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w))
    (hown : ∃ y ∈ (Y o).main, y.network = FatTree.dst ∧ y.nonRouting = false) :
    Q N U o o true (N.system.update o Y #[]) := by
  obtain ⟨st, hst, hup, hinv⟩ := upd hall o hY
  rw [hup]
  obtain ⟨hidx, -, -, -, -⟩ := routerB_parts (routerB_of hall o)
  obtain ⟨_, _, hexp, ⟨p, hp, _, pol, hpol, hred⟩, hself, _⟩ := originB_parts hor
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd heq
  obtain ⟨y, hy, hyn, hynr⟩ := hown
  have hyU : y ∈ U o := (Every.ofKeeps (hY o).1).1 y hy (inBlock_dst hyn)
  obtain ⟨L, hL⟩ := hred y hyU (inBlock_dst hyn) hynr
  -- The originated route is among the candidates, up to its source.
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hc' := hc
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, h1, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    simp only [pure, Except.pure, Except.ok.injEq] at hc'
    have hmemx : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if N.routers[o].config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each h1 hmemx
    have hLzs : L ∈ zs := by
      simp only [hpol] at hzs
      refine collect_mem hzs (x := y) (zs := #[L]) ?_ ?_ (by simp)
      · rw [hidx, states_val]; exact Array.mem_toList_iff.mpr hy
      · rw [hL]; rfl
    have hLo : L ∈ originated := collect_mem h1 hmemx hzs hLzs
    obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hLo
    obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (x := y1) (by simp only [Array.mem_append]; left; left; exact hy1)
    refine ⟨y2, by rw [← hc']; exact hy2, ?_⟩
    have := congrArg Prod.fst hy2k
    simp only [sourceKey] at this
    rw [this, hy1n, redistribute_network hL, hyn]
  obtain ⟨c, hcm, hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[o].index).main) (old := (N.states Y N.routers[o].index).bgp) hcm
  rw [hcn] at hbn
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbnr := origin_cands_nonRouting hor hY hp hc hbc hbn
  rw [← hbest] at hb
  have hbU : b ∈ U o := (Every.ofKeeps hinv.1).2.2.1 b hb (inBlock_dst hbn)
  obtain ⟨hsome, hrecv⟩ := hself b hbU (inBlock_dst hbn) hbnr
  exact ⟨b, hb, hbn, hsome, Or.inl ⟨hexp, hrecv⟩⟩


theorem plainB_parts {v : Fin N.size} (h : plainB N U v = true) :
    N.routers[v].base.all (outsideB blk ·.network) = true ∧
    (∀ y ∈ U v, y.bgp.isSome = true ∧ y.nonRouting = false) ∧
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  simp only [plainB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun y hy => ?_, ?_⟩
  · simp only [Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2 y hy
  · split at h3
    · rename_i p hp; exact ⟨p, hp, by simpa using h3⟩
    · cases h3

theorem linkB_parts {u v : Fin N.size} {l : BgpLink} (h : linkB N U u v l = true) :
    l.sender = u.val ∧ l.session.reverse.additionalPaths = false ∧
    (∃ p, N.routers[u].bgp = some p) ∧
    ∀ w ∈ U u, blk w.network = true → w.bgp.isSome = true →
      ∃ e z, Bgp.exportRoute N.routers[u].config l.session.reverse w = .ok (some e) ∧
        Bgp.importRoute N.routers[v].config l.session e = .ok (some z) ∧ z ∈ U v := by
  simp only [linkB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, Option.isSome_iff_exists.mp h3, fun w hw hb hs => ?_⟩
  simp only [Array.all_eq_true'] at h4
  have := h4 w hw
  rw [hb, hs] at this
  simp only [Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i e he
    split at this
    · rename_i z hz
      exact ⟨e, z, he, hz, by simpa using this⟩
    · cases this
  · cases this

/-- **The CB-edge**: once the sender `u` holds an exported route for the destination and the
next hops of `v`'s routes resolve, `v` selects a route for the destination, active in its main
RIB. -/
theorem edge_vc (hall : allB N U = true) {o u v : Fin N.size} (hvo : v ≠ o)
    (hplain : plainB N U v = true) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    (hlink : linkB N U u v l = true) {Y : Fin N.size → RouterState} (hY : ∀ w, Inv U w (Y w))
    (hQu : Q N U o u true (Y u)) (hQv : Q N U o v false (Y v)) :
    Q N U o v true (N.system.update v Y #[]) := by
  obtain ⟨st, hst, hup, hinv⟩ := upd hall v hY
  rw [hup]
  obtain ⟨hidx, hblock, -, -, -⟩ := routerB_parts (routerB_of hall v)
  obtain ⟨hbase, hUv, p, hp, hmp⟩ := plainB_parts hplain
  obtain ⟨hsender, hadd, ⟨pu, hpu⟩, hsend⟩ := linkB_parts hlink
  simp only [Q, hvo, ite_false] at hQv
  obtain ⟨r, hr, hrn, hrs, hkeep⟩ := hQu
  have hrU : r ∈ U u := (Every.ofKeeps (hY u).1).2.2.1 r hr (inBlock_dst hrn)
  obtain ⟨e, z, he, hz, hzU⟩ := hsend r hrU (inBlock_dst hrn) hrs
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd heq
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsender]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [hsender, states_val] at hxs
  have hexs : e ∈ xs := exports_mem' hxs hpu hadd hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hidx, states_val]; exact hQv z hzU
  have hxs' : N.routers[u].exports (N.states Y l.sender) l.session.reverse = .ok xs := by
    rw [hsender, states_val]; exact hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs' e hexs z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  rw [hyn] at hbn
  rw [← hbest] at hb
  have hbU : b ∈ U v := (Every.ofKeeps hinv.1).2.2.1 b hb (inBlock_dst hbn)
  obtain ⟨hbs, hbnr⟩ := hUv b hbU
  refine ⟨b, hb, hbn, hbs, Or.inr ?_⟩
  obtain ⟨others, hoth, hmain⟩ := step_main_block (U := U) (menu := menu) hst hblock hbase
    (by rw [hidx]; exact (states_inv hY v).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [hp] at hmain
  simp only [exposed_best hmp] at hmain
  rw [hmain]
  apply isActive_mainRib
  apply mem_mainRib_of_only
  · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)
  · exact hbnr
  · intro x hx hxn _
    rcases Array.mem_append.mp hx with hx | hx
    · exact absurd (inBlock_dst (hxn.trans hbn)) (hoth x hx)
    · have hx := (Array.mem_filter.mp hx).1
      rw [hbest] at hx hb
      exact selectBgp_unique hx hb hxn


theorem valleyFreeB_sound {i : Fin N.size} {r : Route} (h : valleyFreeB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    simp only [upThenDownB, decide_eq_true_eq] at h
    obtain ⟨k, _, hup, hdown⟩ := h
    exact ⟨l, hl, l.take k, l.drop k, (List.take_append_drop k l).symm, hup, hdown⟩
  · cases h

end

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph** of the network. -/
def graph (N : Network) (U : Nat → Array Route) (o : Fin N.size) (hall : allB N U = true) :
    SystemCBGraph N.system (FatTree.Quiet N) Bool {} where
  Inv := Inv U
  Q := Q N U o
  roots := roots N U o
  edges := edges N U o
  edge_ne e he := by
    simp only [edges, List.mem_filter, edgeOkB, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.2.1.1.2
  inv_empty v := ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩
  inv_update v Y x hx hY := by
    simp only [FatTree.Quiet] at hx
    subst hx
    obtain ⟨st, _, hup, hinv⟩ := upd hall v hY
    show Inv U v (N.system.update v Y #[])
    rw [hup]; exact hinv
  root_update r hr Y x hx hY hown := by
    simp only [FatTree.Quiet] at hx
    subst hx
    simp only [roots, List.mem_filter, rootOkB, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hr
    obtain ⟨_, ⟨⟨hc, _⟩, hcases⟩ | ⟨⟨⟨hc, hown'⟩, hro⟩, hor⟩⟩ := hr
    · rw [hc]
      rcases hcases with ⟨hro, hor⟩ | hconn
      · obtain ⟨hb, -⟩ := originB_parts hor
        have := origin_conn_root hall r.router (by rw [hro]; exact hb) hY
        simp only [Q, hro, ite_true]
        rw [← hro]; exact this
      · obtain ⟨hro, hconn⟩ := hconn
        simp only [Q, hro, ite_false]
        exact conn_root hall r.router hconn hY
    · rw [hc]
      have h0 := hown false (by rw [hown']; simp)
      rw [hro] at h0 ⊢
      simp only [Q, ite_true] at h0
      exact origin_route_root hall hor hY h0
  edge_update e he Y x hx hY hsrc hown := by
    simp only [FatTree.Quiet] at hx
    subst hx
    simp only [edges, List.mem_filter, edgeOkB, Bool.and_eq_true, decide_eq_true_eq,
      Array.any_eq_true'] at he
    obtain ⟨_, ⟨⟨⟨⟨⟨⟨hprem, hconc⟩, hown'⟩, hdo⟩, _⟩, hplain⟩, l, hl, hlink⟩⟩ := he
    rw [hconc]
    rw [hprem] at hsrc
    have h0 := hown false (by rw [hown']; simp)
    exact edge_vc hall hdo hplain hl hlink hY hsrc h0

/-- **The property**, for any network that passes the checks, from the CB-graph with chains:
with failed links `F` (at most `k`), every edge router selects a route for the destination, and
every selected route for it is valley-free. -/
theorem requirement_except (N : Network) (U : Nat → Array Route) (o : Fin N.size)
    (hall : allB N U = true) (k : Nat) (cert : Fin N.size × Bool → List Chain)
    (hcert : (targets N).all (fun f => chainsOk (roots N U o) (edges N U o) k f.1 f.2 (cert f))
      = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ValleyFreeDespiteFailures.Requirement N) := by
  refine (graph N U o hall).eventuallyStable_chains (X := N.init)
    (fun v => (graph N U o hall).inv_empty v) (targets N) k cert ?_ _ ?_ (FatTree.bothWays N F) F
    hk ?_
  · intro f hf
    simp only [List.all_eq_true] at hcert
    exact hcert f hf
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, true) ∈ targets N := by
        simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Prod.mk.injEq, and_true]
        exact ⟨i, by simp only [isEdgeB, decide_eq_true_eq]; exact hi, rfl⟩
      obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
      exact ⟨r, hr, hrn⟩
    · obtain ⟨hr, hrn⟩ := hr
      have hrU : r ∈ U i := (Every.ofKeeps (hY i).1).2.2.1 r hr (inBlock_dst hrn)
      obtain ⟨-, -, -, -, hvf⟩ := routerB_parts (routerB_of hall i)
      exact valleyFreeB_sound (hvf r hrU (inBlock_dst hrn))
  · intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨bl, hbl, hsend⟩ := hF _ hij
    obtain ⟨-, -, -, hself, -⟩ := routerB_parts (routerB_of hall i)
    have hne : i ≠ j := fun h => hself bl hbl (by rw [hsend, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTreeVF
