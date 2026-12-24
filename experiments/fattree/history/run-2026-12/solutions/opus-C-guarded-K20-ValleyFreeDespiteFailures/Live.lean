import experiments.fattree.runs.trial.Inv

/-!
# The converged predicates and the verification conditions of the CB-graph's roots and edges
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The converged predicates. -/
def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, X => (∀ l ∈ N.routers[v].bgpLinks,
        Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
      (v.val = e00 → ∃ y ∈ X.main, Connected y ∧ y.network = FatTree.dst)
  | .sel, X => ∃ b ∈ X.bgpBest, b.network = FatTree.dst ∧
      (v.val = e00 → Originated b) ∧ (v.val ≠ e00 → (Rib.ofRoutes X.main).isActive b = true)

/-- `edge0_0` has the connected route of its servers. -/
def e00BaseB (N : Network) : Bool :=
  (N.routers[e00]!).base.any fun y => connectedB y && y.network == FatTree.dst && y.metric == 0

/-- The verification conditions of the CB-graph's links (`deliverTable`), for a network `N`. -/
def DeliverVcs (N : Network) : Prop :=
  ∀ (v : Fin N.size), ∀ l ∈ N.routers[v].bgpLinks,
    isEdgeLink (roleIn N l.sender) (roleIn N v) = true → ∀ x : Route, x.network = FatTree.dst →
    (roleIn N l.sender = .e00 → Originated x) → (roleIn N l.sender ≠ .e00 → P (roleIn N l.sender) x) →
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst ∧ z.nextHop = .ip l.session.remoteIp)
      (fun _ => False)

/-- More facts about `N`, for the liveness part. -/
structure LiveFacts (N : Network) : Prop where
  base : e00BaseB N = true
  pol : ((configAt snapshot e00).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true
  deliver : DeliverVcs N

section
variable {N : Network}

theorem mem_mainRib_zero {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (ha : y.admin = 0) (hm : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The main RIB after an update. -/
theorem main_eq (H : NetFacts N) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  unfold FatTree.Quiet at hx; subst hx
  exact update_step H v Y

/-- **Root `conn`.** -/
theorem root_conn (H : NetFacts N) (HL : LiveFacts N) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N v x) : Q N v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := main_eq H v Y x hx
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨hidx, S⟩ := spec H v
  refine ⟨fun l hl => ?_, fun hv => ?_⟩
  · obtain ⟨-, -, -, -, -, hlr⟩ := S.links l hl
    simp only [linkRouteB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      decide_eq_true_eq] at hlr
    obtain ⟨j, hj, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩⟩ := hlr
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (by simp [Array.mem_append, Array.getElem_mem hj])
      hnr ha hm) hnf _ hnet
  · have hb := HL.base
    simp only [e00BaseB, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨j, hj, ⟨⟨hc, hnet⟩, hm⟩⟩ := hb
    have hr : N.routers[e00]! = N.routers[v] := by rw [← hv]; exact getElem!_fin _ _ v.2
    simp only [hr] at hj hc hnet hm
    have hc' := connected_of_B hc
    rw [hmain]
    exact ⟨_, mem_mainRib_zero (by simp [Array.mem_append, Array.getElem_mem hj]) hc'.2.2.2.1
      hc'.2.2.2.2 hm, hc', hnet⟩

theorem foldl_keep (f : Array Route → Route → Array Route)
    (hf : ∀ acc r o, o ∈ acc → ∃ o' ∈ f acc r, o'.network = o.network) :
    ∀ (l : List Route) (acc : Array Route) (o : Route), o ∈ acc →
      ∃ o' ∈ l.foldl f acc, o'.network = o.network := by
  intro l
  induction l with
  | nil => intro acc o ho; exact ⟨o, ho, rfl⟩
  | cons b bs ih =>
    intro acc o ho
    obtain ⟨o', ho', hn⟩ := hf acc b o ho
    obtain ⟨o'', ho'', hn'⟩ := ih _ o' ho'
    exact ⟨o'', ho'', hn'.trans hn⟩

theorem foldl_net (f : Array Route → Route → Array Route)
    (hf : ∀ acc r o, o ∈ acc → ∃ o' ∈ f acc r, o'.network = o.network)
    (hg : ∀ acc r, ∃ o' ∈ f acc r, o'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (z : Route), z ∈ l →
      ∃ o ∈ l.foldl f acc, o.network = z.network := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons b bs ih =>
    intro acc z hz
    rcases List.mem_cons.mp hz with rfl | h
    · obtain ⟨o, ho, hn⟩ := hg acc z
      obtain ⟨o', ho', hn'⟩ := foldl_keep f hf bs _ o ho
      exact ⟨o', ho', hn'.trans hn⟩
    · exact ih _ z h

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ o ∈ localBest p rs, o.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net _ ?_ ?_ _ _ z (Array.mem_toList_iff.mpr hz)
  · intro acc b o ho
    dsimp only
    split
    · exact ⟨o, Array.mem_push_of_mem _ ho, rfl⟩
    · rename_i i hi
      obtain ⟨hil, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ho
        by_cases hji : i = j
        · subst hji
          refine ⟨b, ?_, hpi.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hil
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds]; simp [hji]; exact hj⟩
      · exact ⟨o, ho, rfl⟩
  · intro acc z
    dsimp only
    split
    · exact ⟨z, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hil, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · refine ⟨z, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hil
      · exact ⟨acc[i], Array.getElem_mem hil, hpi.1⟩

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states, v.2]

set_option maxRecDepth 100000 in
/-- **Root `sel`**: `edge0_0` selects its own route once its main RIB has its servers' subnet. -/
theorem root_sel (H : NetFacts N) (HL : LiveFacts N) (w : Fin N.size) (hw : w.val = e00)
    (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N w x) (hY : ∀ w, Inv N w (Y w))
    (hown : Q N w .conn (Y w)) : Q N w .sel (N.system.update w Y x) := by
  have hinv := inv_update H w Y x hx hY
  obtain ⟨st, hst, heq⟩ := main_eq H w Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨hidx, S⟩ := spec H w
  obtain ⟨p, hp, -, hagg⟩ := S.bgp
  obtain ⟨_, _, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[w].index).main)
      (N.states Y N.routers[w].index).bgp cands).2 := by rw [← hsel]
  have hold : N.states Y N.routers[w].index = Y w := by
    rw [hidx]; exact states_self Y _
  obtain ⟨-, hconn⟩ := hown
  obtain ⟨y, hy, hyc, hyn⟩ := hconn hw
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp HL.pol
  have hr : N.routers[e00]! = N.routers[w] := by rw [← hw]; exact getElem!_fin _ _ w.2
  have hp' : (N.routers[e00]!).bgp = some p := by rw [hr]; exact hp
  have ht := H.origin p hp' pol hpol y hyn hyc
  obtain ⟨o, ho, z, rfl, hzO, hzn⟩ := of_triple_ok ht
  have hcfg : N.routers[w].config = configAt snapshot e00 := by rw [← hw]; exact H.cfg w
  have hpols := H.origination p hp'
  rw [hr] at hpols
  -- The candidates: `edge0_0`'s own route is among them.
  have hc0 := hc
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, _, hc⟩ := bind_ok hc
  obtain ⟨received, _, hc⟩ := bind_ok hc
  obtain ⟨external, _, hc⟩ := bind_ok hc
  obtain ⟨aggs, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hmemPol : ((some "~BGP_REDISTRIBUTION_POLICY:default~" : Option String), OriginMechanism.redistribute) ∈
      (if N.routers[w].config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    have : bgpOrigination N.routers[w].config p = _ := hpols
    unfold bgpOrigination at this
    rw [this]; simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmemPol
  have hzorig : z ∈ originated := by
    refine collect_mem horig hmemPol hzs ?_
    simp only [Option.bind_some, hcfg, hpol, hold] at hzs
    refine collect_mem hzs (x := y) (Array.mem_toList_iff.mpr hy) (zs := #[z]) ?_ (by simp)
    simp [ho]; rfl
  obtain ⟨o1, ho1, ho1n⟩ := localBest_net (p := p) hzorig
  obtain ⟨c1, hc1, hk⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ ho1) :
      o1 ∈ localBest p originated ++ _ ++ aggs)
  rw [hc] at hc1
  have hc1n : c1.network = FatTree.dst := by
    have := congrArg Prod.fst hk
    simp only [sourceKey] at this
    rw [this, ho1n, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[w].index).main)
    (old := (N.states Y N.routers[w].index).bgp) hc1
  have hbin : b ∈ st.bgpBest := hbest ▸ hb
  refine ⟨b, hbin, hbn.trans hc1n, fun _ => ?_, fun h => absurd hw h⟩
  have hbP : P (roleIn N w) b :=
    (Every.ofKeepsP hinv).2.2.1 b hbin (show block b.network = true by rw [hbn, hc1n]; simp [block])
  rw [(H.role_e00 w).mpr hw] at hbP
  rcases hbP with hbc | hbo
  · exfalso
    have hbc' : b ∈ cands := mem_selectBgp (Or.inr hb)
    have := bgpCandidates_admin hc0 S.keepsAdmin S.ann hagg (m := 1)
      (by intro e he; rw [S.ext] at he; simp at he) (fun l hl => (S.links l hl).2.2.2.2.1) b hbc'
      hbc.2.2.2.1
    rw [hbc.2.2.2.2] at this
    omega
  · exact hbo

/-- `exports_mem` for a route the router originated, which it sends from its BGP RIB. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hrib : k.config.exportBgpFromBgpRib = true)
    (hself : (r.bgp.map (·.receivedFrom)) = some .self) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hrib, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The BGP RIB selects at most one best path per prefix. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hxp := (arrivalOrder_network (mem_keepBest (mem_bestPath hp))).2
  have hyq := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have hpq : p = q := hxp.symm.trans (hn.trans hyq)
  subst hpq
  rw [hp] at hq
  exact Option.some.inj hq

theorem mem_edgesOf {e : LeanBatfish.Theory.IndexedCBGraph.Edge N.size Idx} (he : e ∈ edgesOf N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      isEdgeLink (roleIn N l.sender) (roleIn N v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edgesOf, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  simp only [edgesToOf, List.mem_filterMap] at hv
  obtain ⟨l, hl, hle⟩ := hv
  rw [getElem!_fin _ _ v.2] at hl
  split at hle
  · rename_i h
    split at hle
    · rename_i hed
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hed, (Option.some.inj hle).symm⟩
    · cases hle
  · cases hle

theorem edge_ne {e : LeanBatfish.Theory.IndexedCBGraph.Edge N.size Idx} (H : NetFacts N) (he : e ∈ edgesOf N) :
    e.src ≠ e.dst := by
  obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edgesOf he
  intro heq
  have := (spec H v).1
  have hne := ((spec H v).2.links l hl).2.1
  apply hne
  rw [this]
  exact congrArg Fin.val heq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The CB-edges**: once the sender selected a route and the receiver's main RIB resolves the
sender's address, the receiver selects a route, active in its main RIB. -/
theorem edge_sel (H : NetFacts N) (HL : LiveFacts N) (v : Fin N.size) (l : BgpLink)
    (hl : l ∈ N.routers[v].bgpLinks) (hlt : l.sender < N.size)
    (hed : isEdgeLink (roleIn N l.sender) (roleIn N v) = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) (hQ : Q N ⟨l.sender, hlt⟩ .sel (Y ⟨l.sender, hlt⟩))
    (hown : Q N v .conn (Y v)) : Q N v .sel (N.system.update v Y x) := by
  -- The sender's route.
  obtain ⟨b, hb, hbn, hbo, hba⟩ := hQ
  have hbP : P (roleIn N l.sender) b :=
    (Every.ofKeepsP (hY ⟨l.sender, hlt⟩)).2.2.1 b hb (show block b.network = true by simp [block, hbn])
  have hre := H.role_e00 ⟨l.sender, hlt⟩
  have hdel := HL.deliver v l hl hed b hbn (fun h => hbo (hre.mp h)) (fun _ => hbP)
  obtain ⟨e', hexp, z, himp, hzn, hznh⟩ := through_of_triple hdel
  -- The receiver's update.
  have hinv := inv_update H v Y x hx hY
  obtain ⟨st, hst, heq⟩ := main_eq H v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨hidx, S⟩ := spec H v
  obtain ⟨p, hp, hmp, -⟩ := S.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main)
      (N.states Y N.routers[v].index).bgp cands).2 := by rw [← hsel]
  have hold : N.states Y N.routers[v].index = Y v := by rw [hidx]; exact states_self Y _
  -- The sender's export.
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsend : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_self Y ⟨l.sender, hlt⟩
  have hxs0 := hxs
  rw [hsend] at hxs
  obtain ⟨hidxu, Su⟩ := spec H ⟨l.sender, hlt⟩
  obtain ⟨pu, hpu, -, -⟩ := Su.bgp
  have hcu : N.routers[l.sender].config = configAt snapshot l.sender := H.cfg ⟨l.sender, hlt⟩
  have hcv : N.routers[v].config = configAt snapshot v := H.cfg v
  have hap := ((S.links l hl).2.2.1)
  rw [← hcu] at hexp
  have hmem : e' ∈ xs := by
    by_cases hu : l.sender = e00
    · obtain ⟨-, a, ha, -, hself, -⟩ := hbo hu
      exact exports_mem_self hxs hpu hap hb Su.exportRib (by simp [ha, hself]) hexp
    · exact exports_mem hxs hpu hap hb (hba hu) hexp
  rw [← hcv] at himp
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, hold]
    simp [hown.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e' hmem z himp hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hb'in : b' ∈ st.bgpBest := hbest ▸ hb'
  -- The receiver is not `edge0_0`.
  have hve : v.val ≠ e00 := by
    intro h
    have := (H.role_e00 v).mpr h
    rw [this] at hed
    cases h' : roleIn N l.sender <;> simp [h', isEdgeLink] at hed
  have hrv : roleIn N v ≠ .e00 := fun h => hve ((H.role_e00 v).mp h)
  refine ⟨b', hb'in, hb'n.trans hyn, fun h => absurd h hve, fun _ => ?_⟩
  -- It is the only route for the destination offered to the main RIB.
  have hb'P : P (roleIn N v) b' :=
    (Every.ofKeepsP hinv).2.2.1 b' hb'in (show block b'.network = true by simp [block, hb'n, hyn])
  have hnr : b'.nonRouting = false := by
    revert hb'P hrv; cases roleIn N v <;> intro hr hP
    all_goals first | exact absurd rfl hr | exact hP.2.2.1
  have hstat' : stat = #[] := by
    have hs := S.statics
    simp only [Fin.getElem_fin] at hs hstat hgens hospf hisis
    unfold Router.activeStatics at hstat
    rw [hs] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    exact hstat
  have hgens' : gens = #[] := by
    have hs := S.gens
    simp only [Fin.getElem_fin] at hs hstat hgens hospf hisis
    unfold Router.generated at hgens
    simp [hs, pure, Except.pure] at hgens
    exact hgens
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    have hs := S.ospf
    simp only [Fin.getElem_fin] at hs hstat hgens hospf hisis
    unfold Router.ospfStep at hospf
    simp only [hs, pure, Except.pure, Except.ok.injEq] at hospf
    rw [← hospf]
  have hisis' : isisRes.2.2 = #[] := by
    have hs := S.isis
    simp only [Fin.getElem_fin] at hs hstat hgens hospf hisis
    unfold Router.isisStep at hisis
    simp only [hs, pure, Except.pure, Except.ok.injEq] at hisis
    rw [← hisis]
  have hexpo : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  have hp2 := hp
  simp only [Fin.getElem_fin] at hp2
  rw [hmain, hstat', hgens', hospf', hisis']
  simp only [Fin.getElem_fin, hp2, hexpo]
  apply isActive_mainRib
  apply mem_mainRib_of_only (by simp [hb'in, hnr]) hnr
  intro y' hy' hy'n hy'nr
  simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy'
  rcases hy' with hy' | ⟨hy', -⟩
  · obtain ⟨he, -⟩ := S.base y' hy' (by simp [block, hy'n, hb'n, hyn])
    exact absurd (hidx ▸ he) hve
  · rw [hbest] at hy' hb'in
    exact selectBgp_unique hy' hb'in hy'n

end

end FatTree.Guarded.K20.Trial
