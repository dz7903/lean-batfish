import LeanBatfishLib

/-!
# Generic facts used by the solution

Small facts about one router's update that the library does not state in the form needed:
locally originated candidates survive `localBest`, a router sends a self-originated best path,
and a route with distance and metric 0 is in the main RIB.
-/

namespace LeanBatfish.Model

/-- A fold whose steps keep the networks they had and add that of the new route keeps a route
for the network of each route it folds. -/
theorem foldl_network {f : Array Route → Route → Array Route}
    (hkeep : ∀ acc r, ∀ z ∈ acc, ∃ w ∈ f acc r, w.network = z.network)
    (hnew : ∀ acc r, ∃ w ∈ f acc r, w.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (y : Route), (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) →
      ∃ z ∈ l.foldl f acc, z.network = y.network := by
  intro l
  induction l with
  | nil => intro acc y h; simpa using h
  | cons a as ih =>
    intro acc y h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzy⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hnew acc y)
      · exact Or.inl h
    · obtain ⟨w, hw, hwz⟩ := hkeep acc a z hz
      exact Or.inr ⟨w, hw, hwz.trans hzy⟩

/-- `localBest` keeps a route for the network of each route it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network ?_ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hy))
  · intro acc a z hz
    dsimp only
    split
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · rename_i i hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        by_cases hji : i = j
        · subst hji
          refine ⟨a, ?_, ?_⟩
          · simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hil, by simp⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            exact hpi.1.symm
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by
            rw [Array.getElem_setIfInBounds_ne]; exact hji⟩
      · exact ⟨z, hz, rfl⟩
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · refine ⟨a, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hil, by simp⟩
      · exact ⟨acc[i], Array.getElem_mem hil, hpi.1⟩

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export: one active in its main RIB, or one it originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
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
    · have hk : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep ⊢
        rcases hkeep with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A routing route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- Without multipath, a BGP RIB exposes its best paths. -/
theorem exposed_of_multipath {st : Bgp.RibSettings} (h : st.multipath = false)
    (kept best : Array Route) : exposed st kept best = best := by
  unfold exposed; simp [h]

/-- A route the router redistributes from its main RIB gives a candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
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
  have hn' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hn
  obtain ⟨zs, hzs⟩ := collect_each horig hn'
  have hyo : y ∈ originated := by
    refine collect_mem horig hn' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwy⟩ := localBest_network (p := p) hyo
  obtain ⟨z, hz, hzw⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨z, hz, ?_⟩
  have : z.network = w.network := congrArg Prod.fst hzw
  rw [this, hwy]

end LeanBatfish.Model
