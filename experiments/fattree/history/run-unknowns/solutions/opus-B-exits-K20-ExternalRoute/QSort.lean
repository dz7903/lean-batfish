module
import all Init.Data.Array.QSort.Basic

/-!
# `Array.qsort` permutes its input

The core library proves nothing about `Array.qsort`; its helpers are private, hence
`import all`.
-/



namespace FatTree.Trial

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
    (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  fun_induction Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w with
  | case1 as i k _ _ _ h hlt ih => exact ih.trans (Vector.swap_perm _ _)
  | case2 as i k _ _ _ h hlt ih => exact ih
  | case3 as i k _ _ _ h => exact Vector.swap_perm (by omega) (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (qpartition_loop_perm _ _ _ _ _ _ _ _ _ _ _).trans ?_
  split <;> split <;> split <;>
    first
    | exact (Vector.swap_perm _ _).trans ((Vector.swap_perm _ _).trans (Vector.swap_perm _ _))
    | exact (Vector.swap_perm _ _).trans (Vector.swap_perm _ _)
    | exact Vector.swap_perm _ _
    | exact Vector.Perm.refl _

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  fun_induction Array.qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi h₁ mid hmid as' heq h₂ =>
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [heq] at this
    exact this
  | case2 as lo hi w hlo hhi h₁ mid hmid as' heq h₂ ih1 _ ih3 =>
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [heq] at this
    exact ih3.trans (ih1.trans this)
  | case3 => exact Vector.Perm.refl _

public theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · rename_i h
    dsimp only
    have hp := qsort_sort_perm lt as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega)
      (by omega)
    have := hp.mem_iff (a := x)
    simp only [← Vector.mem_toArray_iff] at this; simpa using this


end FatTree.Trial
