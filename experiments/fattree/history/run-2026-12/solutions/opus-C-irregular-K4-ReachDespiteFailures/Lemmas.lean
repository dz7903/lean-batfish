import LeanBatfishLib

/-!
# Lemmas about one router's update, for the CB-graph's conditions

* `exports_mem_adv`: `exports_mem` for a session that advertises inactive routes;
* `localBest_network`: locally originated routes keep a route for each prefix;
* `mem_mainRib_zero`: a route of distance and metric 0 enters the main RIB;
* `originated_cands`: a route redistributed from the main RIB has a candidate of its prefix.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy Std.WP

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose steps keep the prefix of every position and add one of the new route's
prefix keeps a route for each prefix it is offered. -/
theorem foldl_networks (g : Array Route → Route → Array Route)
    (hg : ∀ acc r, (∀ i (h : i < acc.size), ∃ j, ∃ h' : j < (g acc r).size,
        (g acc r)[j].network = acc[i].network) ∧
      ∃ j, ∃ h' : j < (g acc r).size, (g acc r)[j].network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ i, ∃ h : i < acc.size, acc[i].network = x.network) →
      ∃ i, ∃ h : i < (l.foldl g acc).size, (l.foldl g acc)[i].network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc x h
    rcases h with h | h
    · cases h
    · simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨i, hi, hn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hg acc x).2
      · exact Or.inl h
    · right
      obtain ⟨j, hj, hjn⟩ := (hg acc a).1 i hi
      exact ⟨j, hj, hjn.trans hn⟩

/-- Locally originated routes keep a route for each prefix they are offered. -/
theorem localBest_network (p : BgpProcess) (rs : Array Route) {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (fun ⟨i, hi, hn⟩ => ⟨_, Array.getElem_mem hi, hn⟩) (foldl_networks _ ?_ rs.toList #[] x (Or.inl (Array.mem_toList_iff.mpr hx)))
  intro acc r
  dsimp only
  split
  · refine ⟨fun i hi => ⟨i, by simp; omega, by simp [Array.getElem_push_lt hi]⟩,
      acc.size, by simp, by simp⟩
  · rename_i k hk
    rw [Array.findIdx?_eq_some_iff_getElem] at hk
    obtain ⟨hk, hpk, _⟩ := hk
    simp only [Bool.and_eq_true, beq_iff_eq] at hpk
    split
    · refine ⟨fun i hi => ⟨i, by simp; omega, ?_⟩, k, by simp; omega, ?_⟩
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi]
        split
        · rename_i hki; subst hki; exact hpk.1.symm
        · rfl
      · simp [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hk]
    · exact ⟨fun i hi => ⟨i, hi, rfl⟩, k, hk, hpk.1⟩


/-- A route of distance and metric 0 enters the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (hk : Rib.mainPreference c = (0, 0)) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  rw [hk]
  simp [Rib.morePreferred]

/-- A route that a router's BGP process redistributes from its old main RIB has a candidate of
its prefix. -/
theorem originated_cands {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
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
  obtain ⟨zs, hzs⟩ := collect_each horig hnm
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hnm hzs hyz
  obtain ⟨w, hw, hwn⟩ := localBest_network p originated hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  exact ⟨z, hz, (congrArg Prod.fst hzk).trans hwn⟩

end FatTree.Irregular.K4.Sol
