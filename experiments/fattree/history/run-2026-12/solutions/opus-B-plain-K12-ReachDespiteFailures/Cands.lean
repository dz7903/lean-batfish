import experiments.fattree.runs.trial.Moves

/-!
# Where the BGP candidates of an update come from (with the origination policies)

`bgpCandidates_from` of the library, keeping track of which origination policy produced an
originated candidate; and the converse for originated routes: a route a router originates
leaves a candidate for its network.
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ nm ∈ bgpOrigination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) ∨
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
      exact ⟨(name, mech), by simpa [bgpOrigination] using hnm, pol, hpol, x,
        Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

theorem fold_keeps_network (g : Array Route → Route → Array Route)
    (hg : ∀ acc a, (∀ y ∈ acc, ∃ z ∈ g acc a, z.network = y.network) ∧
      ∃ z ∈ g acc a, z.network = a.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl g acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hg acc x).2
      · exact Or.inl h
    · obtain ⟨z, hz, hzy⟩ := (hg acc a).1 y hy
      exact Or.inr ⟨z, hz, hzy.trans hyx⟩

theorem set_keeps_network {acc : Array Route} {i : Nat} {a : Route} (hlt : i < acc.size)
    (hnet : acc[i].network = a.network) :
    (∀ y ∈ acc, ∃ z ∈ acc.set! i a, z.network = y.network) ∧
      ∃ z ∈ acc.set! i a, z.network = a.network := by
  have hset : acc.set! i a = acc.set i a hlt := by simp [Array.set!, Array.setIfInBounds, hlt]
  rw [hset]
  refine ⟨fun y hy => ?_, a, Array.mem_set .., rfl⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hji : i = j
  · subst hji
    exact ⟨a, Array.mem_set .., hnet.symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    have h1 : j < (acc.set i a hlt).size := by simpa using hj
    have : (acc.set i a hlt)[j] = acc[j] := Array.getElem_set_ne _ _ hji
    rw [← this]; exact Array.getElem_mem _

/-- `localBest` keeps a route of the network of each route it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_keeps_network _ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, a, Array.mem_push_self, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · exact set_keeps_network hlt hpi.1
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, acc[i], Array.getElem_mem _, hpi.1⟩

/-- A route the router originates leaves a candidate for its network. -/
theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {nm : Option String × OriginMechanism} (hnm : nm ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : nm.1.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hnm' : nm ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    obtain ⟨name, mech⟩ := nm
    simp only [] at hpol hzs hy
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z, hz, hzn⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hz))
  refine ⟨c, hc, ?_⟩
  have : c.network = z.network := congrArg (·.1) hck
  rw [this, hzn]

end FatTree.Sol
