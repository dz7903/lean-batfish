import experiments.fattree.runs.trial.QSort
import LeanBatfish

namespace FatTree.Paths.K4.Trial

open LeanBatfish

theorem mem_dedupFold (l : List Community) (acc : Array Community) (x : Community) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have hc : c ∈ acc := by
        have h' : acc.back? = some c := by simpa using h
        rw [Array.back?_eq_getElem?] at h'
        exact Array.mem_of_getElem? h'
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hc
          · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem mem_ofArray (cs : Array Community) (x : Community) :
    x ∈ (CommunitySet.ofArray cs).toArray ↔ x ∈ cs := by
  unfold CommunitySet.ofArray
  simp only
  rw [← Array.foldl_toList, mem_dedupFold]
  simp [mem_qsort]

theorem contains_ofArray (cs : Array Community) (x : Community) :
    (CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold CommunitySet.contains
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, mem_ofArray]

end FatTree.Paths.K4.Trial
