module

import all Init.Data.Array.QSort.Basic

/-! # `Array.qsort` permutes its input -/


set_option linter.deprecated false

namespace FatTree.Proof

theorem loop_perm {α : Type u} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  induction as, i, k, ilo, ik, w using Array.qpartition.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop.eq_def, dif_pos h, if_pos hlt]
    exact ih.trans (Vector.swap_perm _ _)
  | case2 as i k ilo ik w h hlt ih =>
    rw [Array.qpartition.loop.eq_def, dif_pos h, if_neg hlt]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [Array.qpartition.loop.eq_def, dif_neg h]
    exact Vector.swap_perm (by omega) (by omega)

theorem ite_perm {α : Type u} {n : Nat} {c : Prop} [Decidable c] {as bs : Vector α n}
    (h : bs.Perm as) : (if c then bs else as).Perm as := by
  split
  · exact h
  · exact Vector.Perm.refl _

theorem qpartition_perm {α : Type u} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (loop_perm _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (ite_perm (Vector.swap_perm _ _)).trans ?_
  refine (ite_perm (Vector.swap_perm _ _)).trans ?_
  exact ite_perm (Vector.swap_perm _ _)

theorem sort_perm {α : Type u} (lt : α → α → Bool) {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qsort.sort lt as lo hi w hlo hhi).Perm as := by
  induction as, lo, hi, w, hlo, hhi using Array.qsort.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as1 hp hge =>
    rw [Array.qsort.sort.eq_def, dif_pos h]
    simp only [hp, dif_pos hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at this; exact this
  | case2 as lo hi w hlo hhi h mid hmid as1 hp hge ih1 _ ih2 =>
    rw [Array.qsort.sort.eq_def, dif_pos h]
    simp only [hp, dif_neg hge]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hp] at this
    exact ih2.trans (ih1.trans this)
  | case3 as lo hi w hlo hhi h =>
    rw [Array.qsort.sort.eq_def, dif_neg h]

public theorem mem_qsort {α : Type u} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · exact (sort_perm lt as.toVector _ _ _ _ _).toArray.mem_iff

end FatTree.Proof
