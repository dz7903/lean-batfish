import Lean
import LeanBatfishLib

/-! Membership in community sets built by `CommunitySet.ofArray` (a sort, then a dedup).

Core Lean has no lemma about `Array.qsort`; its auxiliary functions are private, so the
term elaborator `qsort_private%` names their equation lemmas (it only builds a constant). -/

namespace FatTreeProof

open LeanBatfish

open Lean Elab Term Meta in
/-- The private auxiliary constant of `Init.Data.Array.QSort.Basic` with the given name. -/
elab "qsort_private% " s:str : term => do
  let n := (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) ++ s.getString.toName
  let info ← getConstInfo n
  return mkConst n (← info.levelParams.mapM fun _ => mkFreshLevelMVar)

theorem vector_mem_swap {α : Type} {n : Nat} (v : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n)
    (x : α) : x ∈ (v.swap i j hi hj).toArray ↔ x ∈ v.toArray := by
  simp only [Vector.swap, Vector.toArray_mk]
  constructor
  · intro h
    obtain ⟨k, hk, hx⟩ := Array.getElem_of_mem h
    rw [Array.getElem_swap] at hx
    split at hx
    · subst hx; exact Array.getElem_mem _
    · split at hx
      · subst hx; exact Array.getElem_mem _
      · subst hx; exact Array.getElem_mem _
  · intro h
    obtain ⟨k, hk, hx⟩ := Array.getElem_of_mem h
    subst hx
    have hs : (v.toArray.swap i j (by simpa using hi) (by simpa using hj)).size = v.toArray.size := by simp
    by_cases h1 : k = i
    · subst h1
      have := Array.getElem_mem (xs := v.toArray.swap k j (by simpa using hi) (by simpa using hj)) (i := j) (by simpa using hj)
      rw [Array.getElem_swap] at this
      by_cases h2 : j = k
      · subst h2; simpa using this
      · simpa [h2] using this
    · by_cases h2 : k = j
      · subst h2
        have := Array.getElem_mem (xs := v.toArray.swap i k (by simpa using hi) (by simpa using hj)) (i := i) (by simpa using hi)
        rw [Array.getElem_swap] at this
        simpa using this
      · have := Array.getElem_mem (xs := v.toArray.swap i j (by simpa using hi) (by simpa using hj)) (i := k) (by simpa using hk)
        rw [Array.getElem_swap] at this
        simpa [h1, h2] using this

theorem qpartition_loop_mem {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) (x : α) : ∀ m (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
    hi - k = m →
    (x ∈ ((qsort_private% "Array.qpartition.loop") lt lo hi hhi pivot as i k ilo ik w).2.toArray ↔
      x ∈ as.toArray) := by
  intro m
  induction m with
  | zero =>
    intro as i k ilo ik w hm
    rw [qsort_private% "Array.qpartition.loop.eq_def"]
    have : ¬ k < hi := by omega
    simp only [this, dite_false]
    exact vector_mem_swap ..
  | succ m ih =>
    intro as i k ilo ik w hm
    rw [qsort_private% "Array.qpartition.loop.eq_def"]
    have hk : k < hi := by omega
    simp only [hk, dite_true]
    split
    · rw [ih _ _ _ _ _ _ (by omega)]; exact vector_mem_swap ..
    · rw [ih _ _ _ _ _ _ (by omega)]

theorem qpartition_mem {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (x : α) :
    x ∈ (Array.qpartition as lt lo hi w hlo hhi).2.toArray ↔ x ∈ as.toArray := by
  unfold Array.qpartition
  simp only []
  rw [qpartition_loop_mem _ _ _ _ _ _ _ _ _ _ _ _ _ rfl]
  split <;> split <;> split <;> simp only [vector_mem_swap]

theorem qsort_sort_mem {α : Type} (lt : α → α → Bool) (x : α) {n : Nat} :
    ∀ m (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ m →
    (x ∈ ((qsort_private% "Array.qsort.sort") lt as lo hi w hlo hhi).toArray ↔ x ∈ as.toArray) := by
  intro m
  induction m with
  | zero =>
    intro as lo hi w hlo hhi hm
    rw [qsort_private% "Array.qsort.sort.eq_def"]
    have : ¬ lo < hi := by omega
    simp only [this, dite_false]
  | succ m ih =>
    intro as lo hi w hlo hhi hm
    rw [qsort_private% "Array.qsort.sort.eq_def"]
    split
    · rename_i h1
      have hq := qpartition_mem as lt lo hi w hlo hhi x
      revert hq
      generalize Array.qpartition as lt lo hi w hlo hhi = q
      obtain ⟨⟨mid, hmid⟩, as'⟩ := q
      intro hq
      simp only [] at hq ⊢
      split
      · exact hq
      · rename_i h2
        rw [ih _ _ _ _ _ _ (by omega), ih _ _ _ _ _ _ (by omega)]
        exact hq
    · rfl

theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · rfl
  · simp only []
    rw [qsort_sort_mem _ _ _ _ _ _ _ _ _ (Nat.le_refl _)]

theorem mem_dedupBack (xs : List Community) (init : Array Community) (x : Community) :
    x ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) init ↔
      x ∈ init ∨ x ∈ xs := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have : init.back? = some a := by simpa using h
      have ha : a ∈ init := by
        rw [Array.back?_eq_getElem?] at this
        exact Array.mem_of_getElem? this
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl ha
          · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem mem_ofArray (cs : Array Community) (x : Community) :
    x ∈ (CommunitySet.ofArray cs).toArray ↔ x ∈ cs := by
  unfold CommunitySet.ofArray
  simp only []
  rw [← Array.foldl_toList, mem_dedupBack]
  simp [mem_qsort]

theorem contains_ofArray (cs : Array Community) (x : Community) :
    (CommunitySet.ofArray cs).contains x = cs.contains x := by
  unfold CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp [mem_ofArray]

end FatTreeProof
