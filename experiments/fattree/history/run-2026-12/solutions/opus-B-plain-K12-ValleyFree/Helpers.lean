import experiments.fattree.runs.trial.Facts

/-! # Generic facts about tables -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model Reasoning

/-- A routing route with distance 0 and metric 0 is never beaten in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem mem_exports_of {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hinact : s.advertiseInactive = true) {r : Route}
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
    · simp [hinact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- One step of `localBest` keeps a route of each network it has seen. -/
theorem localBest_step_cover (p : BgpProcess) (acc : Array Route) (r : Route) :
    let mech := (r.bgp.map (·.originMechanism)).getD .learned
    let acc' := match acc.findIdx? fun o => o.network == r.network &&
        (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc
    (∃ y ∈ acc', y.network = r.network) ∧ (∀ z ∈ acc, ∃ y ∈ acc', y.network = z.network) := by
  intro mech acc'
  cases hf : acc.findIdx? (fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech) with
  | none =>
    have : acc' = acc.push r := by simp only [acc', hf]
    rw [this]
    exact ⟨⟨r, by simp, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  | some i =>
    obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := by simp [hi]
    by_cases hl : localBest.less p mech r acc[i]! = true
    · have : acc' = acc.set! i r := by simp only [acc', hf, hl, ↓reduceIte]
      rw [this]
      have hri : r ∈ acc.set! i r := by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_def]
        simp only [hi, ↓reduceDIte]
        exact Array.mem_set hi
      refine ⟨⟨r, hri, rfl⟩, fun z hz => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
      by_cases hji : j = i
      · subst hji; exact ⟨r, hri, hpi.1.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.setIfInBounds_def]
        simp only [hi, ↓reduceDIte]
        have : (acc.set i r hi)[j]'(by simp; exact hj) = acc[j] := by
          rw [Array.getElem_set_ne]; exact fun h => hji h.symm
        rw [← this]
        exact Array.getElem_mem _
    · have : acc' = acc := by simp only [acc', hf, hl]; simp
      rw [this]
      exact ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_cover (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨h1, h2⟩ := localBest_step_cover p acc a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h1
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := h2 y hy
      exact Or.inr ⟨y', hy', hy'n.trans hyx⟩

end FatTree.Plain.Trial
