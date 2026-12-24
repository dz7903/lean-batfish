import LeanBatfishLib

/-! # `localBest` keeps a route of each prefix it is offered -/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model

def NetsIn (acc : Array Route) (n : Prefix) : Prop := ∃ y ∈ acc, y.network = n

theorem netsIn_set {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hn : acc[i].network = r.network) {n : Prefix} (h : NetsIn acc n) :
    NetsIn (acc.set! i r) n := by
  obtain ⟨y, hy, hyn⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  simp only [Array.set!_eq_setIfInBounds]
  have hs : (acc.setIfInBounds i r).size = acc.size := Array.size_setIfInBounds
  by_cases hji : i = j
  · subst hji
    refine ⟨r, Array.mem_iff_getElem.mpr ⟨i, by rw [hs]; exact hi, ?_⟩, hn ▸ hyn⟩
    exact Array.getElem_setIfInBounds_self _
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by rw [hs]; exact hj, ?_⟩, hyn⟩
    exact Array.getElem_setIfInBounds_ne _ hji

theorem netsIn_self_set {acc : Array Route} {i : Nat} (hi : i < acc.size) (r : Route) :
    NetsIn (acc.set! i r) r.network := by
  simp only [Array.set!_eq_setIfInBounds]
  have hs : (acc.setIfInBounds i r).size = acc.size := Array.size_setIfInBounds
  exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by rw [hs]; exact hi, Array.getElem_setIfInBounds_self _⟩, rfl⟩

theorem foldl_nets (F : Array Route → Route → Array Route)
    (hF : ∀ acc a n, NetsIn acc n → NetsIn (F acc a) n) (hF2 : ∀ acc a, NetsIn (F acc a) a.network)
    (n : Prefix) : ∀ (l : List Route) (acc : Array Route), ((∃ a ∈ l, a.network = n) ∨ NetsIn acc n) →
      NetsIn (l.foldl F acc) n := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with ⟨b, hb, hbn⟩ | h
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inr (hbn ▸ hF2 acc b)
      · exact Or.inl ⟨b, hb, hbn⟩
    · exact Or.inr (hF acc a n h)

theorem localBest_has (p : BgpProcess) {rs : Array Route} {o : Route} (ho : o ∈ rs) :
    ∃ o' ∈ localBest p rs, o'.network = o.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_nets _ ?_ ?_ o.network rs.toList #[] (Or.inl ⟨o, Array.mem_toList_iff.mpr ho, rfl⟩)
  · intro acc a n h
    dsimp only
    split
    · obtain ⟨y, hy, hyn⟩ := h
      exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · rw [getElem!_pos acc i hlt] at *
        exact netsIn_set hlt hpi.1 h
      · exact h
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · exact netsIn_self_set hlt a
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩

end FatTree.Plain.K12.Proof
