import LeanBatfishLib

/-!
# Facts about one router's update, for the CB-graph

* `exports_mem'`: over a session that advertises inactive routes, a router sends the export of
  each of its best paths (`exports_mem` asks the path to be active in the main RIB).
* `localBest_network`, `bgpCandidates_originated`: a route the router originates by
  redistribution leaves a candidate of its prefix.
* `mem_mainRib_zero`: a route of distance and metric 0 enters the main RIB.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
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
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mem_set_or {acc : Array Route} {i : Nat} (hi : i < acc.size) (a : Route) {y : Route}
    (hy : y ∈ acc) : y ∈ acc.set! i a ∨ y = acc[i] := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hji : j = i
  · subst hji; exact Or.inr rfl
  · left
    rw [Array.set!_eq_setIfInBounds]
    have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
    have := Array.getElem_mem hj'
    rwa [Array.getElem_setIfInBounds_ne hj (Ne.symm hji)] at this

/-- One step of `localBest`'s fold keeps a route of each prefix it had, and gives one of the
new route's prefix. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (a : Route) :
    let acc' := (let mech := (a.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == a.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push a
      | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc)
    (∃ y ∈ acc', y.network = a.network) ∧
      ∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ acc', y.network = n := by
  intro acc'
  show (∃ y ∈ acc', _) ∧ ∀ n, (∃ y ∈ acc, _) → ∃ y ∈ acc', _
  simp only [acc']
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩,
      fun n ⟨y, hy, hn⟩ => ⟨y, Array.mem_push_of_mem _ hy, hn⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hP, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hP
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · have hmem : a ∈ acc.set! i a := by
        rw [Array.set!_eq_setIfInBounds]
        have hs : i < (acc.setIfInBounds i a).size := by simpa using hlt
        have := Array.getElem_mem hs
        simpa using this
      refine ⟨⟨a, hmem, rfl⟩, fun n ⟨y, hy, hn⟩ => ?_⟩
      rcases mem_set_or hlt a hy with h | rfl
      · exact ⟨y, h, hn⟩
      · exact ⟨a, hmem, hP.1 ▸ hn⟩
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hP.1⟩, fun n h => h⟩

/-- Locally originated routes keep a route of each prefix. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ y' ∈ localBest p rs, y'.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ y' ∈ acc, y'.network = y.network) →
      ∃ y' ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y'.network = y.network from this _ _ (Or.inl hy)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step p acc y).1
      · exact Or.inl h
    · exact Or.inr ((localBest_step p acc a).2 _ h)

/-- **A redistributed route leaves a candidate of its prefix.** -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hn⟩ := localBest_network p hyo
  obtain ⟨c, hc, hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hn]

/-- A routing route of distance and metric 0 enters the main RIB: none is preferred to it. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end FatTree.Open.K12.Trial
