import LeanBatfishLib

/-!
# Helper lemmas about one router's update

Facts about `Router.step` that the CB-graph's verification conditions need and that the
library states only in a special case.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export (`Router.exportPairs`'s `keep`). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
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

/-- The main RIB keeps a routing route that no routing route of its prefix beats. -/
theorem mem_mainRib_of_best {rs : Array Route} {r : Route} (hr : r ∈ rs)
    (hnr : r.nonRouting = false)
    (hb : ∀ y ∈ rs, y.network = r.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference r) = false) :
    r ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = r.network
  · right
    exact hb y hy hyn (by simpa using hynr)
  · left; exact hyn

/-- Nothing beats distance 0 and metric 0. -/
theorem morePreferred_zero (k : Nat × Nat) : Rib.morePreferred k (0, 0) = false := by
  simp [Rib.morePreferred]

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  -- Each step keeps a route of every network the accumulator has.
  have step : ∀ (acc : Array Route) (r : Route),
      let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
      (∃ y ∈ acc', y.network = r.network) ∧
        ∀ z ∈ acc, ∃ y ∈ acc', y.network = z.network := by
    intro acc r
    simp only []
    split
    · exact ⟨⟨r, by simp, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      have hget : acc[i]! = acc[i] := by simp [hlt]
      split
      · have hmem : r ∈ acc.set! i r := by
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hlt
        refine ⟨⟨r, hmem, rfl⟩, fun z hz => ?_⟩
        obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
        by_cases hij : i = j
        · subst hij; exact ⟨r, hmem, hpi.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          have : (acc.setIfInBounds i r)[j]'(by simpa using hj) = acc[j] := by
            rw [Array.getElem_setIfInBounds hj]; simp [hij]
          rw [← this]; exact Array.getElem_mem _
      · exact ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step acc x).1
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hy'n⟩ := (step acc a).2 y hy
      exact ⟨y', hy', hy'n.trans hyx⟩

/-- A route redistributed from the old main RIB gives a candidate of its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := hm
    obtain ⟨zs, hzs⟩ := collect_each horig hm'
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y]) ?_ (by simp)
    simp [hy, bind, Except.bind, pure, Except.pure]
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hyo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have := congrArg Prod.fst hy2k
  simp only [sourceKey] at this
  rw [this, hy1n]

end FatTree.Trial
