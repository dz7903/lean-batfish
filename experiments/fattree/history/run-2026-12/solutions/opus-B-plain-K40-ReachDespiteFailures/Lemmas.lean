import LeanBatfishLib

/-! # Small facts about route selection -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route when every routing route offered for its prefix has its
preference. -/
theorem mem_mainRib_of_sameKey {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hsame : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.mainPreference y = Rib.mainPreference s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    rw [hsame y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · exact Or.inl hyn

/-- Choosing among locally originated routes keeps a route for each network. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route),
      ((∃ z ∈ l, z.network = x.network) ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned ==
              (r.bgp.map (·.originMechanism)).getD .learned with
        | none => acc.push r
        | some i => if localBest.less p ((r.bgp.map (·.originMechanism)).getD .learned) r acc[i]!
            then acc.set! i r else acc) acc, y.network = x.network from
    this _ _ (Or.inl ⟨x, hx, rfl⟩)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with ⟨z, hz, _⟩ | h
    · cases hz
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After the step for `a`, either the rest has a witness, or the new accumulator has one.
    by_cases hrest : ∃ z ∈ as, z.network = x.network
    · exact Or.inl hrest
    right
    have hacc : (a.network = x.network) ∨ ∃ y ∈ acc, y.network = x.network := by
      rcases h with ⟨z, hz, hzn⟩ | h
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inl hzn
        · exact absurd ⟨z, hz, hzn⟩ hrest
      · exact Or.inr h
    split
    · rcases hacc with ha | ⟨y, hy, hyn⟩
      · exact ⟨a, Array.mem_push_self, ha⟩
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      have hnet : acc[i].network = a.network := hpi.1
      split
      · simp only [Array.set!_eq_setIfInBounds]
        by_cases han : a.network = x.network
        · refine ⟨a, ?_, han⟩
          simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
          exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
        · rcases hacc with ha | ⟨y, hy, hyn⟩
          · exact absurd ha han
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
            have hji : j ≠ i := by
              rintro rfl; exact han (hnet ▸ hyn)
            refine ⟨acc[j], ?_, hyn⟩
            simp only [Array.setIfInBounds, hlt, ↓reduceDIte]
            exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp [Array.getElem_set, Ne.symm hji]⟩
      · rcases hacc with ha | h
        · exact ⟨acc[i], Array.getElem_mem hlt, hnet.trans ha⟩
        · exact h

end FatTree.Trial
