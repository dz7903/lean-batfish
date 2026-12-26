import Lean
import experiments.fattree.runs.trial.Comms

/-!
# `Array.qsort` keeps the elements of an array

Lean core's `Array.qsort` is implemented by two private functions, `Array.qsort.sort` and
`Array.qpartition.loop` (`Init/Data/Array/QSort/Basic.lean`), about which core states no lemma.
Private names cannot be written in source, so the two term elaborators below only *refer* to
these existing constants (`mkConst`), and the two tactics unfold them with Lean's standard
`unfoldTarget` (what `unfold` does). Everything is then proved from their definitions and
checked by the kernel: both functions only swap elements, so the result is a permutation.
-/

namespace FatTree.Exits.K40.Trial

open Lean Elab Term Tactic Meta

def qsortSortName : Name :=
  ((Name.mkNum `_private.Init.Data.Array.QSort.Basic 0).str "Array" |>.str "qsort" |>.str "sort")
def qloopName : Name :=
  ((Name.mkNum `_private.Init.Data.Array.QSort.Basic 0).str "Array" |>.str "qpartition" |>.str "loop")

/-- The private constant `Array.qsort.sort` of Lean core. -/
elab "qsort_sort%" : term => do
  return mkConst qsortSortName [← mkFreshLevelMVar]

/-- The private constant `Array.qpartition.loop` of Lean core. -/
elab "qloop%" : term => do
  return mkConst qloopName [← mkFreshLevelMVar]

/-- Unfold `Array.qsort.sort` once in the goal. -/
elab "unfold_qsort_sort" : tactic => liftMetaTactic fun g => do
  return [← unfoldTarget g qsortSortName]

/-- Unfold `Array.qpartition.loop` once in the goal. -/
elab "unfold_qloop" : tactic => liftMetaTactic fun g => do
  return [← unfoldTarget g qloopName]

end FatTree.Exits.K40.Trial

namespace FatTree.Exits.K40.Trial

theorem qloop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (qloop% lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  unfold_qloop
  split
  · rename_i h
    split
    · exact (qloop_perm lt lo hi hhi pivot _ (i + 1) (k + 1) (by omega) (by omega) (by omega)).trans
        (Vector.swap_perm (by omega) (by omega))
    · exact qloop_perm lt lo hi hhi pivot as i (k + 1) ilo (by omega) (by omega)
  · exact Vector.swap_perm (by omega) (by omega)
termination_by hi - k

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  dsimp only
  refine (qloop_perm _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have p1 : ∀ (v : Vector α n) (a b : Nat) (ha : a < n) (hb : b < n) (c : Bool),
      (if c = true then v.swap a b ha hb else v).Perm v := by
    intro v a b ha hb c
    split
    · exact Vector.swap_perm ha hb
    · exact Vector.Perm.refl v
  exact ((p1 _ _ _ _ _ _).trans (p1 _ _ _ _ _ _)).trans (p1 _ _ _ _ _ _)

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (qsort_sort% lt as lo hi w hlo hhi).Perm as := by
  unfold_qsort_sort
  split
  · rename_i h₁
    split
    · rename_i mid hmid as' hq
      have hp : as'.Perm as := by
        have := qpartition_perm as lt lo hi w hlo hhi
        rw [hq] at this
        exact this
      split
      · exact hp
      · rename_i h₂
        exact ((qsort_sort_perm lt _ (mid + 1) hi (by omega) (by omega) hhi).trans
          (qsort_sort_perm lt as' lo mid (by omega) hlo (by omega))).trans hp
  · exact Vector.Perm.refl as
termination_by hi - lo

/-- **`Array.qsort` keeps the elements of an array.** -/
theorem qsortMem : QsortMem := by
  intro as lt x
  unfold Array.qsort
  split
  · exact Iff.rfl
  · rename_i h
    dsimp only
    have hp := qsort_sort_perm lt as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega)
    have := hp.mem_iff (a := x)
    simpa [Vector.mem_iff_getElem, Array.mem_iff_getElem] using this

end FatTree.Exits.K40.Trial
