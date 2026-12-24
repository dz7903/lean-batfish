import experiments.fattree.runs.trial.Keep
import LeanBatfishLib.Lemmas.Routing.BgpRoutes
import LeanBatfishLib.Lemmas.Routing.BestRoutes
import LeanBatfishLib.Lemmas.Forwarding.Resolution

/-!
# Lemmas about one update, for the CB-graph's roots and edges

* `exports_mem'`: a router sends the export of a best path it keeps for export: one active in
  its main RIB, or (exporting from the BGP RIB) one it originated.
* `localBest_has`, `cands_orig`: what a router originates reaches its candidates.
* `mem_mainRib_zero`: a routing route of the best preference is in the main RIB.
* `cands_ifaceB`, `best_ifaceB`: the candidates, and so the best paths, of an update are BGP
  routes of the router's interface (`bgpCandidates_fits`, with the solver's conditions).
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-! ## What a router sends -/

/-- A router sends, over a session without add-path, the export of each best path that is
active in its main RIB or that it originated, when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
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
    · rcases hkeep with h | ⟨h1, h2⟩
      · simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## What a router originates -/

theorem foldl_has {f : Array Route → Route → Array Route}
    (hf1 : ∀ acc r n, (∃ w ∈ acc, w.network = n) → ∃ w ∈ f acc r, w.network = n)
    (hf2 : ∀ acc r, ∃ w ∈ f acc r, w.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (n : Prefix),
      ((∃ w ∈ acc, w.network = n) ∨ ∃ z ∈ l, z.network = n) → ∃ w ∈ l.foldl f acc, w.network = n
  | [], acc, n, h => by
    rcases h with h | ⟨z, hz, _⟩
    · exact h
    · cases hz
  | r :: l, acc, n, h => by
    simp only [List.foldl_cons]
    apply foldl_has hf1 hf2 l
    rcases h with h | ⟨z, hz, hzn⟩
    · exact Or.inl (hf1 acc r n h)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl (hzn ▸ hf2 acc z)
      · exact Or.inr ⟨z, hz, hzn⟩

/-- Locally originated routes keep a route for each prefix they are offered. -/
theorem localBest_has (p : BgpProcess) {rs : Array Route} {z : Route} (hz : z ∈ rs) :
    ∃ w ∈ localBest p rs, w.network = z.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_has ?_ ?_ rs.toList #[] z.network (Or.inr ⟨z, Array.mem_toList_iff.mpr hz, rfl⟩)
  · intro acc r n ⟨w, hw, hwn⟩
    dsimp only
    split
    · exact ⟨w, Array.mem_push_of_mem _ hw, hwn⟩
    · rename_i i hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
        obtain ⟨hi', hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, ?_⟩
          · rw [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi', by simp⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            rw [← hwn, hpi.1]
        · refine ⟨acc[j], ?_, hwn⟩
          rw [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
      · exact ⟨w, hw, hwn⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hi', hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · refine ⟨r, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi', by simp⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩

/-- A route the router originates from its main RIB reaches its candidates, as a route for the
same prefix. -/
theorem cands_orig {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol .redistribute x = .ok (some z)) :
    ∃ w ∈ cands, w.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if r.config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs0 := hzs
  simp only [hpol] at hzs
  have hz' : z ∈ zs := collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem hzs0 hz'
  obtain ⟨w, hw, hwn⟩ := localBest_has p hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (x := w) (Array.mem_append_left _ (Array.mem_append_left _ hw))
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hyk
  simp only [sourceKey] at this
  rw [this, hwn]

/-! ## The main RIB -/

/-- A routing route of the best preference, `(0, 0)`, is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (h0 : c.admin = 0) (h1 : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, h0, h1]

end FatTree.Irregular.K4.Trial
