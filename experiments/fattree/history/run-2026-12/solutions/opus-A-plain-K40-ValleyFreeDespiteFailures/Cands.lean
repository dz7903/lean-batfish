import experiments.fattree.runs.trial.Facts

/-! Where the BGP candidates of an update come from, keeping the redistribution policy. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name, mech) ∈ bgpOrigination r.config p ∧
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
  have hfrom := bgpCandidates_from h hy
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
    obtain ⟨⟨name, mech⟩, hmem, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, hmem, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · rcases hfrom with h1 | h2
    · -- a redistributed route is also among the received ones: impossible to tell apart here
      have hy := (Array.mem_filter.mp hy).1
      simp only [Array.mem_append] at hy
      right
      rcases hy with (hy | hy) | hy
      · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
        exact Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩
      · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
        have hl := Array.mem_toList_iff.mp hl
        split at hzs
        · rename_i k hk
          obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
          obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
          exact Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
            mem_ret_toArray hws hy⟩)
        · simp [throw, throwThe, MonadExceptOf.throw] at hzs
      · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
        simp only [] at hzs
        split at hzs
        · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
        · rename_i ip' s he'
          exact Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
            mem_ret_toArray hzs hy⟩))
    · exact Or.inr h2
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))

end FatTree.Plain.K40.Proof
