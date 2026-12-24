import experiments.fattree.runs.trial.Checks

/-!
# Lemmas about one update, for the liveness argument
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- A route of best possible key is kept by the main RIB. -/
theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network (p : BgpProcess) (rs : Array Route) (x : Route) (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        match acc.findIdx? (fun (o : Route) => o.network == r.network &&
            (o.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned ==
              (r.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned) with
        | none => acc.push r
        | some i => if localBest.less p ((r.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned) r acc[i]!
            then acc.set! i r else acc) acc, y.network = x.network from
    this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- The step keeps a route of each network, and has one of `a`'s.
    have hstep : ∀ N, ((∃ y ∈ acc, y.network = N) ∨ a.network = N) → ∃ y ∈ (
        match acc.findIdx? (fun (o : Route) => o.network == a.network &&
            (o.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned ==
              (a.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned) with
        | none => acc.push a
        | some i => if localBest.less p ((a.bgp.map fun (b : BgpAttrs) => b.originMechanism).getD .learned) a acc[i]!
            then acc.set! i a else acc), y.network = N := by
      intro N hN
      split
      · rcases hN with ⟨y, hy, hyN⟩ | hN
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyN⟩
        · exact ⟨a, Array.mem_push_self, hN⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hai : acc[i]!.network = a.network := by
          rw [getElem!_pos acc i hlt]; exact hpi.1
        split
        · try simp only [Array.set!_eq_setIfInBounds]
          rcases hN with ⟨y, hy, hyN⟩ | hN
          · by_cases hya : y.network = a.network
            · exact ⟨a, Array.mem_setIfInBounds hlt, hya ▸ hyN⟩
            · refine ⟨y, ?_, hyN⟩
              obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
              have hji : j ≠ i := by
                rintro rfl; apply hya; rw [← getElem!_pos acc j hj]; exact hai
              refine Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
              first | exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji) | (simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji))
          · exact ⟨a, Array.mem_setIfInBounds hlt, hN⟩
        · rcases hN with ⟨y, hy, hyN⟩ | hN
          · exact ⟨y, hy, hyN⟩
          · exact ⟨acc[i], Array.getElem_mem hlt, by rw [← getElem!_pos acc i hlt, hai, hN]⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep _ (Or.inr rfl))
      · exact Or.inl h
    · exact Or.inr (hstep _ (Or.inl h))

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export: active in its main RIB, or originated by itself. -/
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

/-- The candidates of the BGP RIB have a route for each network of a route the router
originates from its main RIB. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {x : Route} (hx : x ∈ old.main) {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {y : Route}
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
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    have hzs2 := hzs
    simp only [hpol] at hzs2
    exact collect_mem horig hnm hzs (collect_mem hzs2 (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp))
  obtain ⟨y', hy', hn'⟩ := localBest_network p _ y hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y') (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨z, hz, ?_⟩
  have := congrArg Prod.fst hzk
  simp only [sourceKey] at this
  rw [this, hn']

end FatTree.Irregular.K4.Trial
