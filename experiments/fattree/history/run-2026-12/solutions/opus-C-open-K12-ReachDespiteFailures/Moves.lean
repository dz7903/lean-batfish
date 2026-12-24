import LeanBatfishLib

/-!
# How routes move, for the CB-edges

* `exports_mem_adv`: over a session that advertises inactive routes and has no add-path, a
  router sends the export of each of its best paths (`exports_mem` without the main RIB);
* `localBest_network`, `originated_cand`: a route a router redistributes from its main RIB
  leaves a candidate for its prefix.
-/

namespace LeanBatfish.Model

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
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

/-- A fold whose steps keep a route of every prefix seen keeps one at the end. -/
theorem foldl_keeps (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network
  | [], acc, x, h => by
    rcases h with h | h
    · cases h
    · exact h
  | a :: as, acc, x, h => by
    simp only [List.foldl_cons]
    apply foldl_keeps f hf as
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ((hf acc x).1)
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).2 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem setIfInBounds_keeps {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hn : acc[i].network = r.network) :
    (∃ y ∈ acc.setIfInBounds i r, y.network = r.network) ∧
      ∀ y ∈ acc, ∃ y' ∈ acc.setIfInBounds i r, y'.network = y.network := by
  have hr : r ∈ acc.setIfInBounds i r := by
    refine Array.mem_iff_getElem.mpr ⟨i, by simp [hi], ?_⟩
    simp
  refine ⟨⟨r, hr, rfl⟩, fun y hy => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij; exact ⟨r, hr, hn.symm⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [hj], ?_⟩, rfl⟩
    rw [Array.getElem_setIfInBounds hj]; simp [hij]

/-- `localBest` keeps a route of every prefix it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps _ ?_ _ _ x (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hn := hpi.1
    split
    · rw [Array.set!_eq_setIfInBounds]
      exact setIfInBounds_keeps hlt hn
    · refine ⟨⟨acc[i], ?_, hn⟩, fun y hy => ⟨y, hy, rfl⟩⟩
      exact Array.getElem_mem hlt

/-- A route redistributed from the old main RIB leaves a candidate for its prefix. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
    obtain ⟨zs, hzs⟩ := collect_each horig hm'
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_network p hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) :
      y ∈ localBest p originated ++ _ ++ _)
  refine ⟨c, hc, ?_⟩
  have : c.network = y.network := congrArg Prod.fst hck
  rw [this, hyn]

end LeanBatfish.Model
