import LeanBatfishLib

/-!
# Facts about one router's update, for the CB-graph's conditions

* `exports_mem_keep`: a router sends the export of each best path it keeps for export, as
  `exports_mem`, for any reason it keeps it (a route of its own BGP RIB, under
  `exportBgpFromBgpRib`, needs not be active);
* `mem_mainRib_of_key`: the main RIB keeps a route that no route offered for its prefix beats;
* `localBest_exists`, `bgpCandidates_orig`: what a router originates by redistribution leaves a
  candidate for its prefix.
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · simp only [hkeep, ↓reduceIte, he, bind, Except.bind, pure, Except.pure]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The main RIB keeps a routing route that no routing route offered for its prefix beats. -/
theorem mem_mainRib_of_key {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    exact hmin y hy hyn (by simpa using hynr)
  · exact Or.inl hyn

/-- A route of distance 0 and metric 0 is beaten by none. -/
theorem morePreferred_zero (a : Nat × Nat) : Rib.morePreferred a (0, 0) = false := by
  obtain ⟨a1, a2⟩ := a
  simp [Rib.morePreferred]

/-- The main RIB keeps a routing route of distance 0 and metric 0. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs :=
  mem_mainRib_of_key hs hnr fun y _ _ _ => by
    simp only [Rib.mainPreference, ha, hm]
    exact morePreferred_zero _

/-- One step of `localBest` keeps a route for each prefix it had one for, and has one for the
prefix of the route it takes. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
    (∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network) ∧ ∃ y' ∈ acc', y'.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, by simp, rfl⟩⟩
  · rename_i i hi
    have ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨fun y hy => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        by_cases hji : i = j
        · subst hji
          exact ⟨r, by simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]; exact Array.mem_set hlt, hpi.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.set! i r)[j]'(by simp [Array.set!]; exact hj) = acc[j] := by
            simp only [Array.set!]; exact Array.getElem_setIfInBounds_ne hj hji
          rw [← this]
          exact Array.getElem_mem _
      · simp only [Array.set!, Array.setIfInBounds, hlt, dite_true]; exact Array.mem_set hlt
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem _, hpi.1⟩⟩

/-- `localBest` keeps a route for each prefix it is given one for. -/
theorem localBest_exists {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ q, q ∈ l ∨ (∃ y ∈ acc, y.network = q.network) → ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = q.network) by
    exact h _ _ x (Or.inl hx)
  intro l
  induction l with
  | nil =>
    intro acc q hq
    rcases hq with hq | hq
    · cases hq
    · exact hq
  | cons a as ih =>
    intro acc q hq
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨hkeep, hnew⟩ := localBest_step p acc a
    rcases hq with hq | ⟨y, hy, hyq⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inr hnew
      · exact Or.inl hq
    · obtain ⟨y', hy', hyy⟩ := hkeep y hy
      exact Or.inr ⟨y', hy', hyy.trans hyq⟩

/-- A route a router originates by redistributing a route of its old main RIB leaves a
candidate of its BGP RIB for the same prefix. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hn : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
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
  have hyo : y ∈ originated := by
    have hn' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hn
    obtain ⟨zs, hzs⟩ := collect_each horig hn'
    refine collect_mem horig hn' hzs ?_
    simp only [hpol] at hzs
    obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hx)
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) hws ?_
    simp only [hy, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hws
    subst hws
    simp
  obtain ⟨y', hy', hyy⟩ := localBest_exists (p := p) hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (x := y')
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨z, hz, ?_⟩
  have := congrArg (·.1) hzk
  simp only [sourceKey] at this
  rw [this, hyy]

end FatTree.Plain.Trial
