import Lean

/-!
# Quicksort permutes

`Array.qsort` returns a permutation of its input, so it keeps its elements. Its auxiliary
functions are private to the core library; the macros below name them and their unfolding
lemmas.
-/

namespace FatTree.Paths.K4.Trial

open Lean in
/-- `@Array.qsort.sort` (private to the core library). -/
macro "qsortSort" : term => `(@$(mkIdent (Name.mkStr (Name.mkStr (Name.mkStr
  (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) "Array") "qsort") "sort")))
open Lean in
macro "qsortSortEq" : term => return mkIdent (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
  (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) "Array") "qsort") "sort") "eq_def")
open Lean in
/-- `@Array.qpartition.loop` (private to the core library). -/
macro "qpartitionLoop" : term => `(@$(mkIdent (Name.mkStr (Name.mkStr (Name.mkStr
  (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) "Array") "qpartition") "loop")))
open Lean in
macro "qpartitionLoopEq" : term => return mkIdent (Name.mkStr (Name.mkStr (Name.mkStr (Name.mkStr
  (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) "Array") "qpartition") "loop") "eq_def")

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) : ∀ d (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k)
      (w : k ≤ hi), hi - k = d →
      (qpartitionLoop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    rw [qpartitionLoopEq]
    rw [dif_neg (by omega)]
    exact Vector.swap_perm (by omega) (by omega)
  | succ d ih =>
    intro as i k ilo ik w hd
    rw [qpartitionLoopEq]
    rw [dif_pos (by omega)]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  simp only []
  refine (qpartition_loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ rfl).trans ?_
  split <;> split <;> split
  all_goals first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm (by omega) (by omega)
    | exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    | exact ((Vector.swap_perm (by omega) (by omega)).trans
        (Vector.swap_perm (by omega) (by omega))).trans (Vector.swap_perm (by omega) (by omega))

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} : ∀ d (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ d →
    (qsortSort lt as lo hi w hlo hhi).Perm as := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro as lo hi w hlo hhi hd
    rw [qsortSortEq]
    split
    · rename_i h₁
      have hp := qpartition_perm as lt lo hi w hlo hhi
      split
      · rename_i mid hmid as' heq
        rw [heq] at hp
        split
        · exact hp
        · rename_i h₂
          refine ((ih (hi - (mid + 1)) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans ?_)
          exact (ih (mid - lo) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans hp
    · exact Vector.Perm.refl _

theorem mem_qsort {α : Type} {xs : Array α} {lt : α → α → Bool} {x : α} (hx : x ∈ xs) :
    x ∈ xs.qsort lt := by
  unfold Array.qsort
  split
  · exact hx
  · rename_i h
    have hp := qsort_sort_perm lt _ xs.toVector (min 0 (xs.size - 1))
      (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1))) (by omega) (by omega) (by omega)
      (Nat.le_refl _)
    have : x ∈ xs.toVector := by simpa using hx
    have := hp.mem_iff.mpr this
    simpa using this

end FatTree.Paths.K4.Trial
