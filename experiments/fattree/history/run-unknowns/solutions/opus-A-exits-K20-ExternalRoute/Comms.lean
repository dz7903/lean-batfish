import experiments.fattree.runs.trial.QSort
import experiments.fattree.runs.trial.PolicySound

/-! # Membership in community sets -/

namespace FatTree.Proof

open LeanBatfish

theorem mem_dedupFold (l : List Community) (acc : Array Community) (x : Community) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have ha : a ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact Or.inl ha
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

theorem contains_ofArray (xs : Array Community) (x : Community) :
    (CommunitySet.ofArray xs).contains x = xs.contains x := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, ← Array.foldl_toList,
    mem_dedupFold]
  simp [mem_qsort]

theorem contains_unionLit (o : CommunitySet) (lit : Array Community) (x : Community) :
    (unionLit o lit).contains x = (o.contains x || lit.contains x) := by
  unfold unionLit
  rw [contains_ofArray]
  simp only [List.foldl_toArray', List.foldl_cons, List.foldl_nil]
  rw [Bool.eq_iff_iff]
  simp only [Array.contains_iff_mem, Array.mem_append, Bool.or_eq_true]
  have := contains_ofArray lit x
  rw [Bool.eq_iff_iff] at this
  simp only [CommunitySet.contains, Array.contains_iff_mem] at this ⊢
  constructor
  · rintro ((h | h) | h)
    · simp at h
    · exact Or.inl h
    · exact Or.inr (this.1 h)
  · rintro (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (this.2 h)

theorem contains_filter (s : CommunitySet) (p : Community → Bool) (x : Community) :
    (s.filter p).contains x = (s.contains x && p x) := by
  unfold CommunitySet.filter CommunitySet.contains
  rw [Bool.eq_iff_iff]
  simp [Array.contains_iff_mem, Array.mem_filter]

end FatTree.Proof
