import experiments.fattree.runs.trial.Exports

/-!
# The candidates of a router's BGP RIB
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

/-- Locally originated routes keep a route for each network they had. -/
theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ z ∈ acc, z.network = x.network) →
      ∃ z ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        z.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After one step, every network of `acc` and `a`'s network are still there.
    have hstep : ∀ z ∈ acc, ∃ z' ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned ==
              (a.bgp.map (·.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), z'.network = z.network := by
      intro z hz
      split
      · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        split
        · obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
          rw [Array.set!_eq_setIfInBounds]
          by_cases hij : i = j
          · subst hij
            refine ⟨a, Array.mem_setIfInBounds hlt, ?_⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            exact hpi.1.symm
          · refine ⟨acc[j], ?_, rfl⟩
            have : (acc.setIfInBounds i a)[j]'(by simp only [Array.size_setIfInBounds]; exact hj) = acc[j] := by
              rw [Array.getElem_setIfInBounds hj]; simp [hij]
            rw [← this]
            exact Array.getElem_mem _
        · exact ⟨z, hz, rfl⟩
    have hself : ∃ z' ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned ==
              (a.bgp.map (·.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), z'.network = a.network := by
      split
      · exact ⟨a, Array.mem_push_self, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rw [Array.set!_eq_setIfInBounds]
          exact ⟨a, Array.mem_setIfInBounds hlt, rfl⟩
        · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
    rcases h with h | ⟨z, hz, hzx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact hself
      · left; exact h
    · right
      obtain ⟨z', hz', hz'n⟩ := hstep z hz
      exact ⟨z', hz', hz'n.trans hzx⟩

/-- **Where candidates come from**, for routers exporting from the BGP RIB with no
independent network policy: a route redistributed by the redistribution policy, an
announcement, an import of what a neighbor sends, of what a peer outside sends, or an
aggregate. -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) (hnet : p.independentNetworkPolicy = none)
    {y : Route} (hy : y ∈ cands) :
    (∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) ∨
    (∃ a ∈ r.announcements, Bgp.announcementRoute r.config p a = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) ∨
    (∃ a ∈ input, ∃ e, r.externalPeers.find? (·.1 == a.1) = some e ∧
      Bgp.importRoute r.config e.2 a.2 = .ok (some y)) ∨
    (∃ ys, Bgp.aggregateRoutes r.config p
      (if r.config.generateBgpAggregatesFromMainRib then old.main
        else exposed (Bgp.ribSettings p) old.bgp old.bgpBest) oldMain = .ok ys ∧ y ∈ ys) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [hrib, ↓reduceIte, List.mem_cons, Prod.mk.injEq, hnet, List.not_mem_nil,
      or_false] at hnm
    simp only [] at hzs
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i pol hpol
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact ⟨pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      exact Or.inr (Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩)
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr (Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩))
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
          mem_ret_toArray hzs hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))

/-- A route the redistribution policy originates leaves a candidate of the same source as an
originated route of the same network. -/
theorem cands_of_redistributed {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) (hnet : p.independentNetworkPolicy = none)
    {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ z, z.network = y.network ∧
      (∃ x' ∈ old.main, Bgp.redistribute r.config p pol .redistribute x' = .ok (some z)) ∧
      ∃ y' ∈ cands, sourceKey y' = sourceKey z := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    simp only [hrib, ↓reduceIte] at horig
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (p.redistributionPolicy, .redistribute)) (by simp)
    refine collect_mem horig (x := (p.redistributionPolicy, .redistribute)) (by simp) hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z, hz, hzn⟩ := localBest_net p hyo
  have hzo : ∃ x' ∈ old.main, Bgp.redistribute r.config p pol .redistribute x' = .ok (some z) := by
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hz'⟩ := mem_collect horig (mem_localBest hz)
    simp only [hrib, ↓reduceIte, List.mem_cons, Prod.mk.injEq, hnet, List.not_mem_nil,
      or_false] at hnm
    simp only [] at hzs
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hpol] at hzs
      obtain ⟨x', hx', ws, hws, hz'⟩ := mem_collect hzs hz'
      exact ⟨x', Array.mem_toList_iff.mp hx', mem_ret_toArray hws hz'⟩
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hz'
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hz))
  exact ⟨z, hzn, hzo, y', hy', hk⟩

end FatTreeVF
