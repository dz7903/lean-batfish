import LeanBatfishLib

/-!
# Facts about one update, not in the library

* the main RIB keeps a routing route that no route of its prefix is preferred to;
* the locally originated routes keep a route of each prefix (`localBest`);
* the redistributed routes give the BGP RIB a candidate of their prefix;
* a router sends, over a session without add-path, the export of each best path it may
  advertise (`exports_mem`, with the router's own routes as well as the active ones).
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Model

theorem mem_mainRib_of_min {rs : Array Route} {r : Route} (hr : r ∈ rs)
    (hnr : r.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = r.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference r) = false) :
    r ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = r.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- One step of `localBest` keeps a route of each prefix, and adds one of the new route's. -/
theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let f := fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ x ∈ acc, ∃ y ∈ f acc r, y.network = x.network := by
  intro f
  simp only [f]
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun x hx => ⟨x, Array.mem_push_of_mem _ hx, rfl⟩⟩
  · rename_i i hi
    have hlt : i < acc.size := Array.findIdx?_eq_some_iff_getElem.mp hi |>.1
    have hpi := (Array.findIdx?_eq_some_iff_getElem.mp hi).2.1
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hlt]
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun x hx => ?_⟩
      · simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hlt
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, hpi.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hlt
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
          have := Array.getElem_mem hj'
          rwa [Array.getElem_setIfInBounds_ne hj hij] at this
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hpi.1⟩, fun x hx => ⟨x, hx, rfl⟩⟩

/-- `localBest` keeps a route of each prefix it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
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
    have hs := localBest_step p acc a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hs.1
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hs.2 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

/-- A route redistributed from the old main RIB gives the BGP RIB a candidate of its prefix. -/
theorem cands_of_redistribute {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hmem : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {L : Route} (hL : Bgp.redistribute r.config p pol mech x = .ok (some L)) :
    ∃ y ∈ cands, y.network = L.network := by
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
  have hLz : L ∈ zs := collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[L])
    (by simp [hL, bind, Except.bind, pure, Except.pure]) (by simp)
  have hLo := collect_mem horig hmem hzs0 hLz
  obtain ⟨y, hy, hyn⟩ := localBest_network p hLo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hk
  rw [this, hyn]
/-- A router sends, over a session without add-path, the export of each best path that is its
own (with export from the BGP RIB) or active in its main RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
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
    · rcases hkeep with hk | hk
      · simp only [Bool.and_eq_true] at hk
        simp [hk, he, bind, Except.bind, pure, Except.pure]
      · simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.PlainSol
