import LeanBatfishLib

/-!
# Facts about one router's update, for liveness
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model Reasoning

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export: active in its main RIB, or originated by itself when it exports from its
BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true)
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
    · rcases hkeep with ⟨h1, h2⟩ | hact
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A main RIB keeps a routing route when every routing route offered for its prefix has the
same preference. -/
theorem mem_mainRib_of_sameKey {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hkey : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    rw [hkey y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · exact Or.inl hyn

theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

/-! ## Locally originated routes -/

theorem localBest_step_keeps (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
    (∀ y ∈ acc, ∃ y' ∈ acc', y'.network = y.network) ∧ ∃ y' ∈ acc', y'.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨hlt, hnet, _⟩ := hi'
    simp only [Bool.and_eq_true, beq_iff_eq] at hnet
    have hmem : r ∈ acc.set! i r := by
      have := Array.getElem_mem (xs := acc.set! i r) (i := i) (by simp [hlt])
      simpa [Array.set!, Array.setIfInBounds, hlt] using this
    split
    · refine ⟨fun y hy => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hji : i = j
        · subst hji
          exact ⟨r, hmem, hnet.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.set! i r)[j]'(by simp [hj]) = acc[j] := by
            simp [Array.set!, Array.setIfInBounds, hlt, Array.getElem_set, hji]
          rw [← this]; exact Array.getElem_mem _
      · exact hmem
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem _, hnet.1⟩⟩

/-- Every prefix of the routes offered to `localBest` keeps a route. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
    obtain ⟨hkeep, hnew⟩ := localBest_step_keeps p acc a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hnew
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := hkeep y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

/-- The candidates of the BGP RIB include, for each main-RIB route a redistribution policy
redistributes, a route for its prefix. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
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
    have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨w, hw, hwk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) : y ∈ localBest p originated ++
      (announced ++ received ++ external).filter (fun x => match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
  refine ⟨w, hw, ?_⟩
  have : w.network = y.network := congrArg Prod.fst hwk
  rw [this, hyn]

end FatTree.Open.K4.Proof
