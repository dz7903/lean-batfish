import LeanBatfishLib

/-! Facts about selection used by the liveness proof. -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

theorem set_keeps {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hr : acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ z ∈ acc.set! i r, z.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp only [Array.set!_eq_setIfInBounds]
  have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
  refine ⟨(acc.setIfInBounds i r)[j], Array.getElem_mem hj', ?_⟩
  rw [Array.getElem_setIfInBounds hj]
  split
  · rename_i h; subst h; exact hr.symm
  · rfl

theorem set_self {acc : Array Route} {i : Nat} (hi : i < acc.size) (r : Route) :
    r ∈ acc.set! i r := by
  simp only [Array.set!_eq_setIfInBounds]
  have hi' : i < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hi
  have := Array.getElem_mem hi'
  rw [Array.getElem_setIfInBounds hi] at this
  simpa using this

/-- `localBest` keeps a route for every network it is given one for. -/
theorem localBest_nonempty (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- what the step keeps
    have hkeep : ∀ q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = q := by
      intro q ⟨y, hy, hyq⟩
      dsimp only
      split
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyq⟩
      · rename_i i hfi
        obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
        split
        · obtain ⟨z, hz, hzn⟩ := set_keeps hi (r := a) (by simp at hpi; exact hpi.1) hy
          exact ⟨z, hz, hzn.trans hyq⟩
        · exact ⟨y, hy, hyq⟩
    have hnew : ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = a.network := by
      dsimp only
      split
      · exact ⟨a, Array.mem_push_self, rfl⟩
      · rename_i i hfi
        obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
        split
        · exact ⟨a, set_self hi a, rfl⟩
        · refine ⟨acc[i], Array.getElem_mem hi, ?_⟩
          simp at hpi; exact hpi.1
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hnew
      · exact Or.inl h
    · exact Or.inr (hkeep _ h)

/-- A routing route whose main-RIB key no other routing route of its prefix beats is kept. -/
theorem mem_mainRib_of_key {rs : Array Route} {x : Route} (hx : x ∈ rs)
    (hnr : x.nonRouting = false)
    (h : ∀ y ∈ rs, y.network = x.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference x) = false) :
    x ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hx, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = x.network
  · right
    exact h y hy hyn (by simpa using hynr)
  · exact Or.inl hyn

theorem morePreferred_self (k : Nat × Nat) : Rib.morePreferred k k = false := by
  simp [Rib.morePreferred]

theorem morePreferred_zero (k : Nat × Nat) : Rib.morePreferred k (0, 0) = false := by
  simp [Rib.morePreferred]

end FatTree.Trial
