import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

* `mem_mainRib_of_best`: the main RIB keeps a route that no route for its prefix beats;
* `exports_mem_keep`: a router sends the export of each best path it keeps for export
  (active in its main RIB, or its own route on a router that exports from the BGP RIB);
* `localBest_nets`, `bgpCandidates_originated`: a route the router originates by
  redistribution gives a candidate for its prefix.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route that no routing route offered for its prefix beats. -/
theorem mem_mainRib_of_best {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hbest : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · exact Or.inr (hbest y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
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
    · have hk : (s.advertiseInactive || (k.config.exportBgpFromBgpRib &&
          (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        rcases hkeep with h | h <;> simp [h]
      rw [if_pos hk]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Originated routes -/

theorem foldl_nets {f : Array Route → Route → Array Route}
    (hmono : ∀ acc r, ∀ n ∈ acc.map (·.network), n ∈ (f acc r).map (·.network))
    (hself : ∀ acc r, r.network ∈ (f acc r).map (·.network)) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ n ∈ acc.map (·.network), n ∈ (l.foldl f acc).map (·.network)) ∧
      (∀ x ∈ l, x.network ∈ (l.foldl f acc).map (·.network)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨fun n hn => (ih _).1 n (hmono acc a n hn), (ih _).1 _ (hself acc a), (ih _).2⟩

/-- Every prefix of an originated route keeps a route in `localBest`. -/
theorem localBest_nets (p : BgpProcess) (rs : Array Route) :
    ∀ x ∈ rs, ∃ y ∈ localBest p rs, y.network = x.network := by
  intro x hx
  have : x.network ∈ (localBest p rs).map (·.network) := by
    unfold localBest
    rw [← Array.foldl_toList]
    refine (foldl_nets ?_ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
    · intro acc r n hn
      simp only []
      split
      · simp only [Array.map_push, Array.mem_push]; exact Or.inl hn
      · rename_i i hi
        split
        · obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi
          rw [Array.set!, Array.map_setIfInBounds]
          have : (acc.map (·.network)).setIfInBounds i r.network = acc.map (·.network) := by
            rw [← hpi.1]
            simp only [Array.setIfInBounds, Array.size_map, hlt, dite_true]
            have := Array.set_getElem_self (xs := acc.map (·.network)) (i := i) (by simpa using hlt)
            simpa using this
          rw [this]; exact hn
        · exact hn
    · intro acc r
      simp only []
      split
      · simp
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rw [Array.set!, Array.map_setIfInBounds]
          simp only [Array.setIfInBounds, Array.size_map, hlt, dite_true]
          exact Array.mem_set _
        · rw [← hpi.1]
          exact Array.mem_map_of_mem (Array.getElem_mem hlt)
  obtain ⟨y, hy, hyn⟩ := Array.mem_map.mp this
  exact ⟨y, hy, hyn⟩

/-- A route that the router originates by redistributing a route of its main RIB gives a
candidate of its BGP RIB for the same prefix. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hpm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {c : Route} (hc : c ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech c = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by simpa [bgpOrigination] using hpm
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := c) (Array.mem_toList_iff.mpr hc) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_nets p originated y hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) : w ∈ localBest p originated ++ _ ++ _)
  refine ⟨z, hz, ?_⟩
  have := congrArg Prod.fst hzk
  simp only [sourceKey] at this
  rw [this, hwn]

end FatTreeTrial
