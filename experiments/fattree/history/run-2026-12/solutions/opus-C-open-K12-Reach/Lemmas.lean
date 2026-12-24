import experiments.fattree.runs.trial.Inv

/-!
# Facts about one router's update, for the CB-graph

* `localBest_keeps`: local origination keeps a route of each prefix it is offered;
* `exports_mem'`: `exports_mem` for a best path the router keeps for export because it
  originated it (`exportBgpFromBgpRib`), or because it is active;
* `step_shape`: with the checks (no OSPF, IS-IS, statics, generated routes; no multipath), the
  main RIB of an update is made of the configured routes and the best paths.
-/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem foldl_keeps (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) ∧
      ∃ y' ∈ f acc r, y'.network = r.network) :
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
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

theorem localBest_keeps (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps _ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc r
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push.mpr (Or.inl hy), rfl⟩,
      ⟨r, Array.mem_push.mpr (Or.inr rfl), rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · refine ⟨fun y hy => ?_, ?_⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
        refine ⟨(acc.setIfInBounds i r)[j], Array.getElem_mem hj', ?_⟩
        rw [Array.getElem_setIfInBounds hj]
        split
        · rename_i hij; subst hij; exact hpi.1.symm
        · rfl
      · have hi' : i < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hlt
        refine ⟨(acc.setIfInBounds i r)[i], Array.getElem_mem hi', ?_⟩
        rw [Array.getElem_setIfInBounds hlt]
        simp
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

/-- A router sends the export of a best path it keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (r.bgp.map (·.receivedFrom) = some .self ∧ k.config.exportBgpFromBgpRib = true))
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

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v = Y v := by
  simp [Network.states, v.isLt]

/-- The shape of an update that succeeds. -/
theorem step_shape (v : Fin network.size) {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : network.routers[v].step network.routers X input = .ok st) :
    ∃ p, network.routers[v].bgp = some p ∧
      network.routers[v].bgpStep network.routers X (X v) (Rib.ofRoutes (X v).main) input =
        .ok (st.bgp, st.bgpBest) ∧
      st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  have F := facts v
  obtain ⟨p, hp, _, hmp⟩ := F.bgp
  rw [F.index] at hospf hisis hbgp hstat hgens
  have ho : ospfRes = (#[], #[], #[], #[], #[]) := by
    simp only [Router.ospfStep, F.ospf, pure, Except.pure, Except.ok.injEq] at hospf
    exact hospf.symm
  have hi : isisRes = (#[], #[], #[]) := by
    simp only [Router.isisStep, F.isis, pure, Except.pure, Except.ok.injEq] at hisis
    exact hisis.symm
  have hs : stat = #[] := by
    simp only [Router.activeStatics, F.statics, List.toArray, Array.toList_empty,
      Router.collect, pure, Except.pure, Except.ok.injEq] at hstat
    exact hstat.symm
  have hg : gens = #[] := by
    simp only [Router.generated, F.gens, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at hgens
    exact hgens.symm
  refine ⟨p, hp, hbgp, ?_⟩
  rw [hmain, ho, hi, hs, hg, hp]
  simp [exposed, hmp]

end FatTree.Open.K12.Trial
