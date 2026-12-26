import experiments.fattree.runs.trial.Compute

/-!
# What one update does with a route for the destination

Facts about one router's update used by the liveness proof:

* `exports_mem_adv`: over a session that advertises inactive routes, a router sends the export
  of each of its best paths;
* `mem_mainRib_zero`: a routing route with distance and metric 0 is always in the main RIB;
* `resolved_of`: an imported route whose next hop `resolvesOk` checks resolves in a main RIB
  built from the router's base routes;
* `bgpCandidates_orig`: a route redistributed from the main RIB leaves a candidate for its
  network.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Reasoning

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) :
    e ∈ xs := by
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

/-- A routing route with distance and metric 0 is always in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- An imported route whose next hop `resolvesOk` checks resolves in a main RIB built from the
router's base routes. -/
theorem resolved_of {r : Router} {rs : Array Route} {z : Route} (h : resolvesOk r z = true) :
    resolvedIn (Rib.ofRoutes (mainRib (r.base ++ rs))) z = true := by
  unfold resolvesOk at h
  unfold resolvedIn
  cases hz : z.nextHop with
  | ip nh =>
    simp only [hz, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      obtain ⟨c, hc, hcov⟩ := Array.any_eq_true'.mp h
      simp only [coverOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcov
      obtain ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩ := hcov
      exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ hc) hnr ha hm) hnf
        c.network.len.isLt hnet
  | iface _ _ => simp [hz] at h ⊢
  | discard => simp [hz] at h ⊢

/-! ## Locally originated routes -/

/-- A fold whose step keeps a route of each network it had, and one of the network of the new
route, keeps a route of the network of each route it folds. -/
theorem foldl_keeps_network (f : Array Route → Route → Array Route)
    (h1 : ∀ acc r, ∃ b ∈ f acc r, b.network = r.network)
    (h2 : ∀ acc r a, a ∈ acc → ∃ b ∈ f acc r, b.network = a.network)
    {rs : Array Route} {y : Route} (hy : y ∈ rs) (init : Array Route) :
    ∃ b ∈ rs.foldl f init, b.network = y.network := by
  rw [← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ a ∈ acc, a.network = y.network) →
      ∃ b ∈ l.foldl f acc, b.network = y.network from this _ _ (Or.inl hy)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨a, ha, han⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact h1 acc y
      · exact Or.inl h
    · right
      obtain ⟨b, hb, hbn⟩ := h2 acc x a ha
      exact ⟨b, hb, hbn.trans han⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ b ∈ localBest p rs, b.network = y.network := by
  unfold localBest
  apply foldl_keeps_network _ _ _ hy
  · intro acc r
    simp only []
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · exact ⟨r, by rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩
  · intro acc r a ha
    simp only []
    split
    · exact ⟨a, Array.mem_push_of_mem _ ha, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ha
        rw [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_setIfInBounds hlt, hp.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          rw [← Array.getElem_setIfInBounds_ne (a := r) hj hij]
          exact Array.getElem_mem _
      · exact ⟨a, ha, rfl⟩

/-- A route redistributed from the main RIB leaves a candidate for its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) (by simpa [bgpOrigination] using hnm)
    refine collect_mem horig (x := (name, mech)) (by simpa [bgpOrigination] using hnm) hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨b, hb, hbn⟩ := localBest_network (p := p) hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hb) :
      b ∈ localBest p originated ++ _ ++ aggs)
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hbn⟩

end FatTree.Trial
