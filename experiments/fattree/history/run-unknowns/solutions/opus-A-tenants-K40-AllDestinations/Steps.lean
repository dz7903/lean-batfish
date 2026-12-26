import LeanBatfishLib

/-!
# Facts about one router's update, used by the liveness proof
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp only [hn] at h
        cases hp : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
        | none =>
          simp only [hp, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h; split <;> simp
        | some pol =>
          simp only [hp] at h
          obtain ⟨o, ho, h⟩ := bind_ok h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          split at h
          · cases h; rw [process_protocol ho]; split <;> simp
          · cases h

/-- No candidate of the BGP RIB is a connected route, when the router has no announcements
and no aggregates and receives nothing from outside. -/
theorem cands_not_connected {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, y.protocol ≠ .connected := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hx]; simp
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hx with h | h <;> rw [h] <;> simp
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-! ## Locally originated routes become candidates -/

theorem foldl_cover (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) ∧
      ∃ y ∈ f acc r, y.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) → ∃ y ∈ l.foldl f acc, y.network = x.network
  | [], acc, x, h => by
    rcases h with h | h
    · cases h
    · simpa using h
  | a :: l, acc, x, h => by
    simp only [List.foldl_cons]
    apply foldl_cover f hf l
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem setIfInBounds_cover {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hnet : acc[i].network = r.network) :
    (∀ z ∈ acc, ∃ y ∈ acc.setIfInBounds i r, y.network = z.network) ∧
      ∃ y ∈ acc.setIfInBounds i r, y.network = r.network := by
  have hi' : i < (acc.setIfInBounds i r).size := by simp [hi]
  have hr : r ∈ acc.setIfInBounds i r := by
    have := Array.getElem_mem hi'
    rwa [Array.getElem_setIfInBounds_self] at this
  refine ⟨fun z hz => ?_, ⟨r, hr, rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
  by_cases hij : i = j
  · subst hij; exact ⟨r, hr, hnet.symm⟩
  · refine ⟨(acc.setIfInBounds i r)[j]'(by simp [hj]), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_setIfInBounds hj, if_neg hij]

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    split
    · rw [Array.set!_eq_setIfInBounds]
      refine setIfInBounds_cover hlt ?_
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact hp.1
    · exact ⟨fun z hz => ⟨z, hz, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, by
        simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1⟩⟩

/-- A main-RIB route that an origination policy redistributes gives a candidate for its
network. -/
theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hn⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨c, hc, ?_⟩
  have : c.network = y'.network := congrArg Prod.fst hk
  rw [this, hn]

/-! ## What a router sends -/

/-- `exports_mem`, for any best path the router keeps for export. -/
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
    · rcases hkeep with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end Trial
