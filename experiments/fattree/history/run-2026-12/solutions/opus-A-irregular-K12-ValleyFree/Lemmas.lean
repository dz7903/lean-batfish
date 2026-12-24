import LeanBatfishLib

/-!
# Facts about one router's update, for the liveness proof
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem set_networks {acc : Array Route} {a : Route} {i : Nat} (hi : i < acc.size)
    (hia : acc[i].network = a.network) :
    (∀ y ∈ acc, ∃ z ∈ acc.set! i a, z.network = y.network) ∧
    (∃ y ∈ acc.set! i a, y.network = a.network) := by
  refine ⟨fun y hy => ?_, ⟨a, ?_, rfl⟩⟩
  · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
    by_cases hij : i = j
    · subst hij
      exact ⟨a, by simp [Array.set!, Array.mem_setIfInBounds, hi], hia.symm⟩
    · refine ⟨acc[j], ?_, rfl⟩
      rw [Array.mem_iff_getElem]
      refine ⟨j, by simp [Array.set!]; exact hj, ?_⟩
      simp only [Array.set!]; rw [Array.getElem_setIfInBounds]; simp [hij]; exact hj
  · simp [Array.set!, Array.mem_setIfInBounds, hi]

theorem fold_networks (f : Array Route → Route → Array Route)
    (hstep : ∀ acc a, (∀ y ∈ acc, ∃ z ∈ f acc a, z.network = y.network) ∧
      ∃ z ∈ f acc a, z.network = a.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    by_cases has : x ∈ as
    · exact ih _ (Or.inl has)
    · apply ih
      right
      rcases h with h | ⟨y, hy, hyx⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact (hstep acc x).2
        · exact absurd h has
      · obtain ⟨z, hz, hzy⟩ := (hstep acc a).1 y hy
        exact ⟨z, hz, hzy.trans hyx⟩

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_networks _ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨_, Array.mem_push_self, rfl⟩⟩
  · rename_i i hfind
    obtain ⟨hi, hcond, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfind
    have hia : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1
    split
    · exact set_networks hi hia
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hi, hia⟩⟩

/-- The BGP RIB has one best path per network. -/
theorem selectBgp_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {x₁ x₂ : Route} (h₁ : x₁ ∈ (selectBgp st main old cands).2)
    (h₂ : x₂ ∈ (selectBgp st main old cands).2) (hn : x₁.network = x₂.network) : x₁ = x₂ := by
  obtain ⟨p₁, _, hb₁⟩ := (selectBgp_best st main old cands).2 x₁ h₁
  obtain ⟨p₂, _, hb₂⟩ := (selectBgp_best st main old cands).2 x₂ h₂
  have e₁ := (arrivalOrder_network (mem_keepBest (mem_bestPath hb₁))).2
  have e₂ := (arrivalOrder_network (mem_keepBest (mem_bestPath hb₂))).2
  subst e₁ e₂
  rw [hn, hb₂] at hb₁
  exact (Option.some.inj hb₁).symm

/-- A router sends, over a session without add-path, the export of each of its best paths that
is active in its main RIB, or that it originated when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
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
    · rcases hact with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The candidates hold, for some route the router originates from its main RIB, a route from
the same source. -/
theorem originated_cands {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {nm : Option String × OriginMechanism} (hnm : nm ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : nm.1.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol nm.2 x = .ok (some z)) :
    ∃ y ∈ cands, ∃ w, sourceKey y = sourceKey w ∧ w.network = z.network ∧
      ∃ nm ∈ bgpOrigination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
        ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some w) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : nm ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    simpa [bgpOrigination] using hnm
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    obtain ⟨name, mech⟩ := nm
    simp only [] at hpol hz hzs
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwz⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyw⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨y, hy, w, hyw, hwz, ?_⟩
  have hwo := mem_localBest hw
  obtain ⟨⟨name, mech⟩, hnm2, zs, hzs, hwzs⟩ := mem_collect horig hwo
  simp only [] at hzs
  split at hzs
  · simp [pure, Except.pure] at hzs; subst hzs; simp at hwzs
  · rename_i pol' hpol'
    obtain ⟨x', hx', ws, hws, hw'⟩ := mem_collect hzs hwzs
    refine ⟨(name, mech), ?_, pol', hpol', x', Array.mem_toList_iff.mp hx', mem_ret_toArray hws hw'⟩
    simpa [bgpOrigination] using hnm2

end LeanBatfish.Model
