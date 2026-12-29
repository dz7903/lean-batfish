import LeanBatfish
import Lean.Meta.Tactic.Unfold

/-!
# `Array.qsort` permutes its input

`Array.qsort` is defined with two auxiliary functions that are private to the core module
`Init.Data.Array.QSort.Basic` (`Array.qsort.sort` and `Array.qpartition.loop`), so they cannot be
named here. The two tactics below unfold them exactly as `unfold` would if their names could be
written: they call Lean's `unfoldTarget` on the private names. They add nothing but the
equation lemmas Lean generates for any `unfold`.
-/

open Lean Elab Tactic Meta in
/-- `unfold Array.qsort.sort` (a private auxiliary of core's `Array.qsort`). -/
elab "unfold_qsort_sort" : tactic => do
  let n := Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ `Array.qsort.sort
  liftMetaTactic1 fun g => do return some (← unfoldTarget g n)

open Lean Elab Tactic Meta in
/-- `unfold Array.qpartition.loop` (a private auxiliary of core's `Array.qpartition`). -/
elab "unfold_qpartition_loop" : tactic => do
  let n := Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ `Array.qpartition.loop
  liftMetaTactic1 fun g => do return some (← unfoldTarget g n)


open Lean Elab Term in
/-- The private constant `Array.qpartition.loop` of core, at universe 0. -/
elab "qpLoop%" : term => do
  return mkConst (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ `Array.qpartition.loop) [Level.zero]

open Lean Elab Term in
/-- The private constant `Array.qsort.sort` of core, at universe 0. -/
elab "qsSort%" : term => do
  return mkConst (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ `Array.qsort.sort) [Level.zero]

namespace FT

theorem vperm {α : Type} {n : Nat} {xs ys : Vector α n} (h : xs.Perm ys) : xs.toList.Perm ys.toList := by
  rcases xs with ⟨xs, hx⟩; rcases ys with ⟨ys, hy⟩
  exact h.toArray.toList

theorem swap_perm' {α : Type} {n : Nat} (xs : Vector α n) (i j : Nat) (h1 : i < n) (h2 : j < n) :
    (xs.swap i j h1 h2).toList.Perm xs.toList := vperm (Vector.swap_perm h1 h2)

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ m (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k = m →
      ((qpLoop% lt lo hi hhi pivot as i k ilo ik w).2).toList.Perm as.toList := by
  intro m
  induction m with
  | zero =>
    intro as i k ilo ik w hm
    unfold_qpartition_loop
    rw [dif_neg (by omega)]
    apply swap_perm' <;> omega
  | succ m ih =>
    intro as i k ilo ik w hm
    unfold_qpartition_loop
    rw [dif_pos (by omega)]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (by apply swap_perm')
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.toList.Perm as.toList := by
  unfold Array.qpartition
  simp only
  have key : ∀ (c : Prop) [Decidable c] (v : Vector α n) i j h1 h2,
      (if c then v.swap i j h1 h2 else v).toList.Perm v.toList := by
    intro c _ v i j h1 h2; split
    · apply swap_perm'
    · exact List.Perm.refl _
  refine (loop_perm _ _ _ _ _ _ _ _ _ _ _ _ rfl).trans ?_
  refine (key _ _ _ _ _ _).trans ?_
  refine (key _ _ _ _ _ _).trans ?_
  exact key _ _ _ _ _ _

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ m (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ m →
      (qsSort% lt as lo hi w hlo hhi).toList.Perm as.toList := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro as lo hi w hlo hhi hm
    unfold_qsort_sort
    split
    · rename_i h1
      split
      · rename_i midN hmid0 as' heq
        have hp : as'.toList.Perm as.toList := by
          have := qpartition_perm as lt lo hi (by omega) hlo hhi
          rw [heq] at this; exact this
        split
        · exact hp
        · rename_i h2
          refine (ih (hi - (midN + 1)) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans ?_
          refine (ih (midN - lo) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans hp
    · exact List.Perm.refl _

theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool) :
    (as.qsort lt).toList.Perm as.toList := by
  unfold Array.qsort
  split
  · exact List.Perm.refl _
  · simp only
    exact sort_perm lt _ _ _ _ _ _ _ (Nat.le_refl _)

theorem mem_qsort {α : Type} {as : Array α} {lt : α → α → Bool} {x : α} :
    x ∈ as.qsort lt ↔ x ∈ as := by
  rw [← Array.mem_toList_iff, ← Array.mem_toList_iff]
  exact (qsort_perm as lt).mem_iff

end FT
