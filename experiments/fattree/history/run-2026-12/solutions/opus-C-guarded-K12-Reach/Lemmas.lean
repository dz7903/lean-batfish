import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph's conditions

* `exports_mem'`: a router sends the export of a best path that is active in its main RIB or,
  on a router that exports from its BGP RIB, that it originated;
* `cands_originated`: what a router redistributes from its main RIB is among its BGP candidates
  (a candidate for the same prefix);
* `mem_mainRib_min`: a route of the least distance and metric is in the main RIB;
* `exposed_single`: without multipath, a BGP RIB exposes its best paths.
-/

namespace LeanBatfish.Model

open Reasoning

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

/-- A fold that keeps the prefixes it has seen and adds the prefix of each route. -/
theorem foldl_nets {f : Array Route → Route → Array Route}
    (hA : ∀ acc r n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc r, y.network = n)
    (hB : ∀ acc r, ∃ y ∈ f acc r, y.network = r.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ l.foldl f acc, y.network = n) ∧
      ∀ z ∈ l, ∃ y ∈ l.foldl f acc, y.network = z.network := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun n h => h, fun z hz => by cases hz⟩
  | cons a as ih =>
    intro acc
    refine ⟨fun n h => (ih (f acc a)).1 n (hA acc a n h), fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact (ih (f acc z)).1 _ (hB acc z)
    · exact (ih (f acc a)).2 z hz

/-- `localBest` keeps a route for each prefix it is offered. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_nets ?_ ?_ rs.toList #[]).2 z (Array.mem_toList_iff.mpr hz)
  · intro acc r n ⟨y, hy, hyn⟩
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      obtain ⟨hlt, hpred, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hji : j = i
        · subst hji
          refine ⟨r, ?_, ?_⟩
          · rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
          · rw [← hyn, hpred.1]
        · refine ⟨acc[j], ?_, hyn⟩
          rw [Array.set!_eq_setIfInBounds, Array.mem_iff_getElem]
          refine ⟨j, by simpa using hj, ?_⟩
          rw [Array.getElem_setIfInBounds_ne (by simpa using hj) (Ne.symm hji)]
      · exact ⟨y, hy, hyn⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpred, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      split
      · exact ⟨r, by rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpred.1⟩

/-- **What a router redistributes is a candidate**: a route for its prefix is among the
candidates of the BGP RIB. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hmem : (name, mech) ∈ bgpOrigination r.config p)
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
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_net (p := p) hzo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) :
      y1 ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨y2, hy2, ?_⟩
  have := congrArg Prod.fst hy2k
  simp only [sourceKey] at this
  rw [this, hy1n]

/-- A routing route of the least distance and metric is in the main RIB. -/
theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- Without multipath, a BGP RIB exposes its best paths. -/
theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

end LeanBatfish.Model
