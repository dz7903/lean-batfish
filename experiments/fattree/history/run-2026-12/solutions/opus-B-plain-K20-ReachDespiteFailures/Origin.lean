import experiments.fattree.runs.trial.Step

/-! Where BGP candidates come from, keeping the redistribution policy. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem cand_origin {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ originationPolicies r.config p ∧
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

/-- `localBest` keeps a route of each network. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
    have key : ∀ w, (w = a ∨ w ∈ acc) → ∃ z ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (fun (x : BgpAttrs) => x.originMechanism)).getD .learned ==
              (a.bgp.map (fun (x : BgpAttrs) => x.originMechanism)).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map (fun (x : BgpAttrs) => x.originMechanism)).getD .learned) a acc[i]!
              then acc.set! i a else acc), z.network = w.network := by
      intro w hw
      split
      · rcases hw with rfl | hw
        · exact ⟨w, Array.mem_push_self, rfl⟩
        · exact ⟨w, Array.mem_push_of_mem _ hw, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hq
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hw with rfl | hw
          · exact ⟨w, by simpa using Array.mem_setIfInBounds hlt, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
            by_cases hij : i = j
            · subst hij
              exact ⟨a, by simpa using Array.mem_setIfInBounds hlt, hq.1.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              rw [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
        · rcases hw with rfl | hw
          · exact ⟨acc[i], Array.getElem_mem hlt, hq.1⟩
          · exact ⟨w, hw, rfl⟩
    rcases h with h | ⟨z, hz, hzx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (key x (Or.inl rfl))
      · exact Or.inl h
    · obtain ⟨z', hz', e⟩ := key z (Or.inr hz)
      exact Or.inr ⟨z', hz', e.trans hzx⟩

end FatTreeRF
