import LeanBatfish
import experiments.fattree.runs.trial.QSort

/-!
# Membership in community sets

`CommunitySet.ofArray` sorts with `Array.qsort` and drops duplicates; it keeps the members.
-/

namespace FatTree.Trial

open LeanBatfish

theorem mem_foldl_dedup (l : List Community) (acc : Array Community) (x : Community) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    split
    · rename_i h
      have hc : c ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hc
        · exact Or.inr h
    · simp only [Array.mem_push]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = xs.contains c := by
  unfold CommunitySet.ofArray CommunitySet.contains
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem]
  dsimp only
  rw [← Array.foldl_toList, mem_foldl_dedup]
  simp only [Array.not_mem_empty, false_or, Array.mem_toList_iff]
  exact mem_qsort _ _ _

theorem contains_union (a b : CommunitySet) (c : Community) :
    (a.union b).contains c = (a.contains c || b.contains c) := by
  unfold CommunitySet.union
  rw [contains_ofArray]
  simp [CommunitySet.contains]

end FatTree.Trial
