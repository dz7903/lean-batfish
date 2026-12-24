import experiments.fattree.runs.trial.Plan

/-!
# Facts about one router's update, for the CB-graph

What an update does with the routes for the destination: what a router sends of the routes it
selects (`exports_mem'`), what the origin's candidates include (`bgpCandidates_orig`), that the
BGP RIB keeps one best path per prefix (`selectBgp_best_unique`), and that a main RIB holds
routing routes only (`nonRouting_of_mainRib`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy Reasoning

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export: active in its main RIB, or originated by itself when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose steps keep a route of each network and add one of the new route's network
ends with a route of each network it was given. -/
theorem foldl_cover (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) ∧
      ∃ y ∈ f acc r, y.network = r.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hf acc _).2)
      · exact ih _ (Or.inl h)
    · obtain ⟨z, hz, hzy⟩ := (hf acc a).1 y hy
      exact ih _ (Or.inr ⟨z, hz, hzy.trans hyx⟩)

/-- `localBest` keeps a route of each network it is given one for. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover _ ?_ _ #[] (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · have hmem : r ∈ acc.set! i r := by
        have := Array.getElem_mem (xs := acc.set! i r) (i := i) (by simp [hlt])
        simpa [Array.set!, Array.setIfInBounds, hlt] using this
      refine ⟨fun z hz => ?_, ⟨r, hmem, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
      by_cases hij : i = j
      · subst hij
        exact ⟨r, hmem, hpi.1.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have : (acc.set! i r)[j]'(by simp [hj]) = acc[j] := by
          simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]
          exact Array.getElem_set_ne _ _ hij
        rw [← this]; exact Array.getElem_mem _
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem _, hpi.1⟩⟩

/-- The candidates of the BGP RIB include a route for each route the router redistributes
from its old main RIB. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
    obtain ⟨zs, hzs⟩ := collect_each horig hm'
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyz⟩ := localBest_network (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hk
  rw [this, hyz]

/-- The BGP RIB has at most one best path per prefix. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2)
    (hy : y ∈ (selectBgp st main old cands).2) (hxy : x.network = y.network) : x = y := by
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q', _, hq'⟩ := (selectBgp_best st main old cands).2 y hy
  have h1 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have h2 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq'))).2
  have : q = q' := h1.symm.trans (hxy.trans h2)
  subst this
  rw [hq] at hq'
  exact Option.some.inj hq'

/-- A main RIB holds routing routes only. -/
theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

end FatTree.Trial
