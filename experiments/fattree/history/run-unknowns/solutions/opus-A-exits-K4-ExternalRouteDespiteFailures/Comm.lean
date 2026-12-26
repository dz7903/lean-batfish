import LeanBatfish

/-!
# Community sets: membership after `CommunitySet.ofArray`

`Array.qsort` is a permutation, so `ofArray` keeps exactly the members of its input. Core has
no lemma about `qsort`, and its helpers are private: the macros below only name them.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish

open Lean in
/-- Names the private helper `Array.<suffix>` of core's `Init.Data.Array.QSort.Basic`. -/
macro "qsort_private%" suffix:ident : term =>
  let id := mkIdent (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ `Array ++ suffix.getId)
  `(@$id)

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      Vector.Perm ((qsort_private% qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2 as := by
  intro as i k ilo ik w
  induction as, i, k, ilo, ik, w using (qsort_private% qpartition.loop.induct) (lt := lt) (hhi := hhi)
    (pivot := pivot) with
  | case1 as i k ilo ik w h hlt ih =>
    rw [qsort_private% qpartition.loop.eq_def]; simp only [h, hlt, dite_true, ite_true]
    exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 as i k ilo ik w h hlt ih =>
    rw [qsort_private% qpartition.loop.eq_def]; simp only [h, hlt, dite_true]
    simpa using ih
  | case3 as i k ilo ik w h =>
    rw [qsort_private% qpartition.loop.eq_def]; simp only [h, dite_false]
    exact Vector.swap_perm (by omega) (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qpartition as lt lo hi w hlo hhi).2 as := by
  unfold Array.qpartition
  refine (qpartition_loop_perm lt lo hi hhi _ _ _ _ _ _ _).trans ?_
  have h1 : ∀ (c : Bool) (bs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n),
      Vector.Perm (if c = true then bs.swap i j hi hj else bs) bs := by
    intro c bs i j hi hj; split
    · exact Vector.swap_perm hi hj
    · exact Vector.Perm.refl _
  exact (h1 _ _ _ _ _ _).trans ((h1 _ _ _ _ _ _).trans (h1 _ _ _ _ _ _))

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      Vector.Perm ((qsort_private% qsort.sort) lt as lo hi w hlo hhi) as := by
  intro as lo hi w hlo hhi
  induction as, lo, hi, w, hlo, hhi using (qsort_private% qsort.sort.induct) (lt := lt) with
  | case1 as lo hi w hlo hhi h₁ mid hmid as' hp h₂ =>
    rw [qsort_private% qsort.sort.eq_def]; simp only [h₁, dite_true, hp, h₂]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at this; exact this
  | case2 as lo hi w hlo hhi h₁ mid hmid as' hp h₂ ih1 _ ih2 =>
    rw [qsort_private% qsort.sort.eq_def]; simp only [h₁, dite_true, hp, h₂, dite_false]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at this
    exact ih2.trans (ih1.trans this)
  | case3 as lo hi w hlo hhi h₁ =>
    rw [qsort_private% qsort.sort.eq_def]; simp only [h₁, dite_false]; exact Vector.Perm.refl _

theorem mem_qsort {α : Type} (xs : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ xs.qsort lt ↔ x ∈ xs := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · rename_i h
    rw [Vector.mem_toArray_iff, (qsort_sort_perm lt xs.toVector _ _ _ _ _).mem_iff]
    simp

theorem mem_dedupConsec (xs : List Community) (acc : Array Community) (x : Community) :
    x ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      constructor
      · rintro (h1 | h1) <;> simp [h1]
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl (Array.mem_of_back? h)
        · exact Or.inr h1
    · simp only [Array.mem_push]
      constructor
      · rintro ((h1 | h1) | h1) <;> simp [h1]
      · rintro (h1 | h1 | h1) <;> simp [h1]

theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = decide (c ∈ xs) := by
  simp only [CommunitySet.contains, CommunitySet.ofArray]
  rw [← Array.foldl_toList]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, decide_eq_true_eq, mem_dedupConsec, Array.mem_toList_iff,
    mem_qsort]
  simp

end FatTree.Exits.K4.Trial
