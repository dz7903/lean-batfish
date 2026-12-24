import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

Generic facts about the semantics, not about the fat tree:

* `exports_mem_keep`: a router sends the export of each best path it keeps for sending (its own
  routes, or routes active in its main RIB);
* `localBest_network`: locally originated routes keep a route for each of their networks;
* `selectBgp_best_unique`: the BGP RIB has at most one best path per prefix;
* `mainRib_nonRouting`: the main RIB has no non-routing route.
-/

namespace LeanBatfish.Model

open Reasoning

/-- A router sends, over a session without add-path, the export of each best path that is its
own (on a router that exports from its BGP RIB) or is active in its main RIB. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧
        (r.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with ⟨h1, h2⟩ | h
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Locally originated routes keep a route for each network they are offered. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize (#[] : Array Route) = init
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After the step, every network of `acc` and `a`'s network still have a route.
    have step : ∀ z, (z = a ∨ z ∈ acc) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = z.network := by
      intro z hz
      dsimp only
      split
      · rcases hz with rfl | hz
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
        split
        · -- `a` replaces `acc[i]`, of the same network.
          have hmemA : a ∈ acc.set! i a := by
            simp only [Array.set!_eq_setIfInBounds]
            rw [Array.mem_iff_getElem]
            exact ⟨i, by simp [hlt], by simp⟩
          rcases hz with rfl | hz
          · exact ⟨z, hmemA, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hij : i = j
            · subst hij
              exact ⟨a, hmemA, hnet.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!_eq_setIfInBounds]
              rw [Array.mem_iff_getElem]
              refine ⟨j, by simp [hj], ?_⟩
              exact Array.getElem_setIfInBounds_ne _ hij
        · rcases hz with rfl | hz
          · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
          · exact ⟨z, hz, rfl⟩
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step x (Or.inl rfl))
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := step y (Or.inr hy)
      exact Or.inr ⟨y', hy', hy'n.trans hyn⟩

/-- The network of a best path picked at a prefix is that prefix. -/
theorem bestAt_network {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {p : Prefix} {b : Route} (h : bestAt st main old cands p = some b) : b.network = p :=
  (arrivalOrder_network (mem_keepBest (mem_bestPath h))).2

/-- The BGP RIB has at most one best path for each prefix. -/
theorem selectBgp_best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x y : Route} (hx : x ∈ (selectBgp st main old cands).2)
    (hy : y ∈ (selectBgp st main old cands).2) (hn : x.network = y.network) : x = y := by
  obtain ⟨p, _, hp⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 y hy
  have hpq : p = q := by rw [← bestAt_network hp, ← bestAt_network hq, hn]
  subst hpq
  rw [hp] at hq
  exact Option.some.inj hq

/-- The main RIB holds no non-routing route. -/
theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

end LeanBatfish.Model

namespace LeanBatfish.Model

open Reasoning

/-- A route the router originates by redistribution gives a candidate of its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x y : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[y])
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hmem hzs hyz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source (rs := localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨z, hz, (congrArg Prod.fst hzk).trans hy1n⟩

end LeanBatfish.Model
