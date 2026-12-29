module

import all Init.Data.Array.QSort.Basic

/-!
# `Array.qsort` permutes its input

The helpers of `Array.qsort` are private to their module; `import all` gives access to them.
-/

namespace Company.QS

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro as i k ilo ik w
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct (lt := lt) (lo := lo) (hi := hi) (hhi := hhi) (pivot := pivot) with
  | case1 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]; simp only [h, ↓reduceDIte, hlt, ↓reduceIte]
    exact ih.trans (Vector.swap_perm _ _)
  | case2 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop]; simp only [h, ↓reduceDIte, hlt, Bool.false_eq_true, ↓reduceIte]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [Array.qpartition.loop]; simp only [h, ↓reduceDIte]
    exact Vector.swap_perm _ _

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (loop_perm _ _ _ _ _ _ _ _ _ _ _).trans ?_
  split <;> split <;> split <;>
    first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm _ _
    | exact (Vector.swap_perm _ _).trans (Vector.swap_perm _ _)
    | exact ((Vector.swap_perm _ _).trans (Vector.swap_perm _ _)).trans (Vector.swap_perm _ _)

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  intro as lo hi w hlo hhi
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct (lt := lt) with
  | case1 as lo hi w hlo hhi hlt mid hmid as1 hq hge =>
    rw [Array.qsort.sort]; simp only [hlt, ↓reduceDIte, hq, hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this; exact this
  | case2 as lo hi w hlo hhi hlt mid hmid as1 hq hge ih1 _ ih3 =>
    rw [Array.qsort.sort]; simp only [hlt, ↓reduceDIte, hq, hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this
    exact (ih3.trans ih1).trans this
  | case3 as lo hi w hlo hhi hlt =>
    rw [Array.qsort.sort]; simp only [hlt, ↓reduceDIte]
    exact Vector.Perm.refl _

end Company.QS

namespace Company.QS

public theorem mem_qsort {α : Type} (xs : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ xs.qsort lt ↔ x ∈ xs := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · have := sort_perm lt xs.toVector (min 0 (xs.size - 1)) (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1)))
      (by omega) (by omega) (by omega)
    have h2 := Vector.Perm.mem_iff this (a := x)
    simpa using h2

end Company.QS
