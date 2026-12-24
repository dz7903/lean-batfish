import experiments.fattree.runs.trial.Facts

/-!
# Facts about one router's update, for routers without OSPF, IS-IS, conditional static routes
and generated routes
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The main RIB after an update: the best of the base routes and the routes the BGP RIB
exposes. -/
theorem main_decomp {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hs : r.conditionalStatics = #[])
    (hg : r.vrf.generatedRoutes = #[]) (ho : r.ospf = none) (hi : r.isis = none) {p : BgpProcess}
    (hp : r.bgp = some p) :
    st.main = mainRib (r.base ++ (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter
      (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ := step_parts h
  have h1 : stat = #[] := by
    simp only [Router.activeStatics, hs] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    exact hstat
  have h2 : gens = #[] := by
    simp only [Router.generated, hg] at hgens
    simp [pure, Except.pure] at hgens
    exact hgens
  have h3 : ospfRes.2.2.2.2 = #[] := by
    simp only [Router.ospfStep, ho] at hospf
    simp [pure, Except.pure] at hospf
    rw [← hospf]
  have h4 : isisRes.2.2 = #[] := by
    simp only [Router.isisStep, hi] at hisis
    simp [pure, Except.pure] at hisis
    rw [← hisis]
  rw [hmain, h1, h2, h3, h4]
  simp only [Array.append_empty, hp]

theorem exposed_eq {p : BgpProcess} (hm : (Bgp.ribSettings p).multipath = false)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  simp [exposed, hm]

/-- A route of a main RIB is never beaten by a routing route offered for its prefix. -/
theorem mainRib_least {rs : Array Route} {y c : Route} (hy : y ∈ mainRib rs) (hc : c ∈ rs)
    (hcn : c.nonRouting = false) (hn : c.network = y.network) :
    Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false := by
  unfold mainRib bestBy at hy
  have hy := (Array.mem_filter.mp (mem_dedup hy)).2
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hy
  rcases hy c (Array.mem_filter.mpr ⟨hc, by simp [hcn]⟩) with h | h
  · exact absurd hn h
  · exact h

/-- Replacing a route by one of the same prefix keeps every prefix. -/
theorem set_networks {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) :
    (∀ y ∈ acc, ∃ y' ∈ acc.setIfInBounds i r, y'.network = y.network) ∧
      r ∈ acc.setIfInBounds i r := by
  have hsz : i < (acc.setIfInBounds i r).size := by simpa using hi
  have hr : r ∈ acc.setIfInBounds i r := by
    have := Array.getElem_mem hsz
    rwa [Array.getElem_setIfInBounds_self] at this
  refine ⟨fun y hy => ?_, hr⟩
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij; exact ⟨r, hr, hn.symm⟩
  · refine ⟨(acc.setIfInBounds i r)[j]'(by simpa using hj), Array.getElem_mem _, ?_⟩
    rw [Array.getElem_setIfInBounds_ne hj hij]

/-- Every prefix that one of the routes has stays in `localBest`. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize hf : (fun (acc : Array Route) (r : Route) =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) = f
  -- One step keeps every prefix and adds the route's.
  have hstep : ∀ acc r, (∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network) ∧
      ∃ y' ∈ f acc r, y'.network = r.network := by
    intro acc r
    subst hf
    simp only []
    split
    · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, r, by simp, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hq, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hq
      have hget : acc[i]! = acc[i] := getElem!_pos acc i hlt
      split
      · simp only [Array.set!_eq_setIfInBounds]
        obtain ⟨h1, h2⟩ := set_networks hlt hq.1
        exact ⟨h1, r, h2, rfl⟩
      · exact ⟨fun y hy => ⟨y, hy, rfl⟩, acc[i], Array.getElem_mem hlt, hq.1⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network from this _ _ (Or.inl hx)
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
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h'
      · exact ih _ (Or.inr (hstep acc x).2)
      · exact ih _ (Or.inl h')
    · obtain ⟨y', hy', hn'⟩ := (hstep acc a).1 y hy
      exact ih _ (Or.inr ⟨y', hy', hn'.trans hyn⟩)

/-- A router that exports from its BGP RIB sends, over a session without add-path, the export of
each of its best paths that it originated itself, active or not. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : k.config.exportBgpFromBgpRib = true) {a : BgpAttrs} (hra : r.bgp = some a)
    (hself : a.receivedFrom = .self) {e : Route}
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
    · simp [hkeep, hra, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Plain.K4.Trial
