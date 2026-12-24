import LeanBatfishLib

/-!
# Lemmas for the converged predicates: what one update builds

Generic facts about a router's update used by the CB-roots and CB-edges: a base route of the
best distance stays in the main RIB, a router sends the export of each of its best paths over a
session that advertises inactive routes, and a locally originated route leaves a route for its
network among the candidates.
-/

namespace LeanBatfish.Model

/-- A routing route of distance and metric 0 is in the main RIB built from routes it is among. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hz : Rib.mainPreference s = (0, 0)) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  rw [hz]
  simp [Rib.morePreferred]

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem_inactive {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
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
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mem_set_network {acc : Array Route} {i : Nat} {r y : Route} (hy : y ∈ acc)
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  rw [Array.set!_eq_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hj, (hi hj).symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    have := Array.getElem_setIfInBounds_ne (xs := acc) (a := r) hj hij
    rw [← this]
    exact Array.getElem_mem _

theorem foldl_keeps (f : Array Route → Route → Array Route)
    (hf : ∀ acc a z, (z = a ∨ ∃ y ∈ acc, y.network = z.network) →
      ∃ y ∈ f acc a, y.network = z.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc x h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x x (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (hf acc a x (Or.inr h))

/-- Among the locally originated routes, one of each network stays. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps _ ?_ rs.toList #[] x (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a z hz
  dsimp only
  split
  · rcases hz with rfl | ⟨y, hy, hyz⟩
    · exact ⟨z, Array.mem_push_self, rfl⟩
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyz⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rcases hz with rfl | ⟨y, hy, hyz⟩
      · rw [Array.set!_eq_setIfInBounds]
        exact ⟨z, Array.mem_setIfInBounds hlt, rfl⟩
      · obtain ⟨y', hy', hy'n⟩ := mem_set_network (r := a) (i := i) hy (fun _ => hpi.1)
        exact ⟨y', hy', hy'n.trans hyz⟩
    · rcases hz with rfl | ⟨y, hy, hyz⟩
      · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
      · exact ⟨y, hy, hyz⟩

/-- **A redistributed route leaves a candidate of its network**: the redistribution, by the
redistribution policy, of a route of the old main RIB. -/
theorem bgpCandidates_redistributed {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : String} (hname : p.redistributionPolicy = some name) {pol : RoutingPolicy}
    (hpol : r.config.routingPolicies.find? name = some pol) {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzo : z ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hname, Option.bind_some, hpol] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[z]) ?_ (by simp)
    simp [hz, bind, Except.bind, pure, Except.pure]
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hyn]

end LeanBatfish.Model
