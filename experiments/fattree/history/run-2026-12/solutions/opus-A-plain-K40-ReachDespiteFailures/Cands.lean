import experiments.fattree.runs.trial.Exports

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- The origination policies of `bgpCandidates`. -/
abbrev origPolicies (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

/-- Where candidates come from, with the origination policy. -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ origPolicies r.config p ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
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
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, hnm, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_exists {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (∀ n, (∃ y ∈ l, y.network = n) ∨ (∃ z ∈ acc, z.network = n) →
        ∃ z ∈ l.foldl (fun acc r =>
          let mech := (r.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == r.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push r
          | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          z.network = n) by
    exact this l #[] x.network (Or.inl ⟨x, hx, rfl⟩)
  intro l
  induction l with
  | nil =>
    intro acc n h
    rcases h with ⟨y, hy, _⟩ | h
    · cases hy
    · exact h
  | cons a as ih =>
    intro acc n h
    simp only [List.foldl_cons]
    apply ih
    -- The step keeps a route of every network it had, and adds `a`'s.
    have hstep : ∀ m, (m = a.network ∨ ∃ z ∈ acc, z.network = m) →
        ∃ z ∈ (match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
                (a.bgp.map BgpAttrs.originMechanism).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), z.network = m := by
      intro m hm
      split
      · rcases hm with rfl | ⟨z, hz, rfl⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hil, hip, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hip
        have hanet : acc[i].network = a.network := hip.1
        split
        · rcases hm with rfl | ⟨z, hz, rfl⟩
          · refine ⟨a, ?_, rfl⟩
            simp [Array.set!, Array.setIfInBounds, hil]; exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hil, by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hji : j = i
            · subst hji
              refine ⟨a, ?_, hanet.symm⟩
              simp [Array.set!, Array.setIfInBounds, hil]; exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hil, by simp⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!, Array.setIfInBounds, hil, dite_true]
              rw [Array.mem_iff_getElem]
              refine ⟨j, by simpa using hj, ?_⟩
              rw [Array.getElem_set]
              simp [Ne.symm hji]
        · rcases hm with rfl | ⟨z, hz, rfl⟩
          · exact ⟨acc[i], Array.getElem_mem hil, hanet⟩
          · exact ⟨z, hz, rfl⟩
    rcases h with ⟨y, hy, rfl⟩ | ⟨z, hz, rfl⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (hstep _ (Or.inl rfl))
      · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr (hstep _ (Or.inr ⟨z, hz, rfl⟩))


/-- A route the router originates for some network reaches its candidates (a route of the same
network does). -/
theorem orig_mem {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ origPolicies r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hr : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs⟩ := collect_each horig hnm
  have hyz : y ∈ zs := by
    simp only [] at hzs
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hr, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hnm hzs hyz
  obtain ⟨z, hz, hzn⟩ := localBest_exists (p := p) hyo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hz))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  rw [this, hzn]

end FatTreeProof
