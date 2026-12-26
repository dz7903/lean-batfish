import Lean

/-!
# `Array.qsort` permutes its input

`CommunitySet.ofArray` sorts with `Array.qsort`, whose helpers are private to
`Init.Data.Array.QSort.Basic`. `qsort_private% n` names one of them and `unfold_qsort n` unfolds
it; they only elaborate a constant and an `unfold`.
-/

namespace FatTreeProof

open Lean Elab Tactic in
/-- `unfold` a private helper of `Init.Data.Array.QSort.Basic`. -/
elab "unfold_qsort " id:ident : tactic => do
  let n := mkPrivateNameCore `Init.Data.Array.QSort.Basic id.getId
  evalTactic (← `(tactic| unfold $(mkIdent n)))

open Lean Elab Term Meta in
/-- A private helper of `Init.Data.Array.QSort.Basic`. -/
elab "qsort_private% " id:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore `Init.Data.Array.QSort.Basic id.getId)

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) :
    ∀ d (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k = d →
      ((qsort_private% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    unfold_qsort Array.qpartition.loop
    have : ¬ k < hi := by omega
    simp only [this, dite_false]
    exact Vector.swap_perm _ _
  | succ d ih =>
    intro as i k ilo ik w hd
    unfold_qsort Array.qpartition.loop
    have : k < hi := by omega
    simp only [this, dite_true]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm _ _)
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (qpartition_loop_perm _ _ _ _ _ _ _ _ _ _ _ _ rfl).trans ?_
  split <;> split <;> split <;>
    first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm _ _
    | exact (Vector.swap_perm _ _).trans (Vector.swap_perm _ _)
    | exact ((Vector.swap_perm _ _).trans (Vector.swap_perm _ _)).trans (Vector.swap_perm _ _)

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ d (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo = d →
      ((qsort_private% Array.qsort.sort) lt as lo hi w hlo hhi).Perm as := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro as lo hi w hlo hhi hd
  unfold_qsort Array.qsort.sort
  split
  · rename_i h₁
    split
    rename_i mid hmid as' hq
    have hp : as'.Perm as := by
      have := qpartition_perm as lt lo hi w hlo hhi
      rw [hq] at this; exact this
    split
    · exact hp
    · rename_i h₂
      refine (ih (hi - (mid + 1)) (by omega) _ _ _ _ _ _ rfl).trans ?_
      exact (ih (mid - lo) (by omega) _ _ _ _ _ _ rfl).trans hp
  · exact Vector.Perm.refl _

theorem vec_mem {α : Type} {n : Nat} {v w : Vector α n} (h : v.Perm w) {x : α} :
    x ∈ v.toArray ↔ x ∈ w.toArray :=
  (Vector.perm_iff_toArray_perm.mp h).mem_iff

theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · have key : ∀ lo hi w hlo hhi,
        ((qsort_private% Array.qsort.sort) lt as.toVector lo hi w hlo hhi).Perm as.toVector :=
      fun lo hi w hlo hhi => sort_perm lt _ _ lo hi w hlo hhi rfl
    refine (vec_mem (key _ _ _ _ _)).trans ?_
    simp

end FatTreeProof
