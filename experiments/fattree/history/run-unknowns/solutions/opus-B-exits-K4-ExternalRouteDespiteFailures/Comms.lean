import Lean
import LeanBatfishLib
import experiments.fattree.runs.trial.PolicyEval

/-!
# Membership in community sets

`CommunitySet.ofArray` sorts with `Array.qsort` and removes duplicates; it keeps exactly the
communities of the array (`contains_ofArray`). The core library has no lemmas about
`Array.qsort`, whose recursive parts are private to `Init.Data.Array.QSort.Basic`;
`qsort_private%` names them (it only refers to existing constants).
-/

open Lean Elab Term Meta in
/-- A private constant of `Init.Data.Array.QSort.Basic`. -/
elab "qsort_private% " id:ident : term => do
  mkConstWithFreshMVarLevels (Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ id.getId)

namespace FatTree.Sol

open LeanBatfish

section
variable {α : Type} (lt : α → α → Bool)

theorem loop_perm {n : Nat} (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k < m →
      ((qsort_private% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2.toList.Perm
        as.toList := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro as i k ilo ik w hm
    rw [qsort_private% Array.qpartition.loop.eq_def]
    split
    · split
      · refine (ih _ _ _ _ _ _ (by omega)).trans ?_
        exact Vector.perm_iff_toList_perm.mp (Vector.swap_perm _ _)
      · exact ih _ _ _ _ _ _ (by omega)
    · exact Vector.perm_iff_toList_perm.mp (Vector.swap_perm (by omega) hhi)

theorem ite_swap_perm {n : Nat} {v : Vector α n} {c : Prop} [Decidable c] {i j : Nat} (hi : i < n)
    (hj : j < n) : (if c then v.swap i j hi hj else v).toList.Perm v.toList := by
  split
  · exact Vector.perm_iff_toList_perm.mp (Vector.swap_perm hi hj)
  · exact List.Perm.refl _

theorem qpartition_perm {n : Nat} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n)
    (hhi : hi < n) : (Array.qpartition as lt lo hi w hlo hhi).2.toList.Perm as.toList := by
  unfold Array.qpartition
  simp only []
  refine (loop_perm lt lo hi hhi _ (hi - lo + 1) _ _ _ _ _ _ (by omega)).trans ?_
  exact (ite_swap_perm _ _).trans ((ite_swap_perm _ _).trans (ite_swap_perm _ _))

theorem sort_perm {n : Nat} : ∀ (m : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n), hi - lo < m →
    ((qsort_private% Array.qsort.sort) lt as lo hi w hlo hhi).toList.Perm as.toList := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ m ih =>
    intro as lo hi w hlo hhi hm
    rw [qsort_private% Array.qsort.sort.eq_def]
    split
    · split
      rename_i mid hmid as' hq
      have hp : as'.toList.Perm as.toList := by
        have := qpartition_perm lt as lo hi w hlo hhi
        rw [hq] at this
        exact this
      split
      · exact hp
      · refine (ih _ _ _ _ _ _ (by omega)).trans ?_
        exact (ih _ _ _ _ _ _ (by omega)).trans hp
    · exact List.Perm.refl _

theorem mem_qsort (as : Array α) (x : α) : x ∈ as.qsort lt ↔ x ∈ as := by
  have key : ∀ lo hi w hlo hhi,
      x ∈ ((qsort_private% Array.qsort.sort) lt as.toVector lo hi w hlo hhi).toArray ↔ x ∈ as := by
    intro lo hi w hlo hhi
    rw [← Array.mem_toList_iff, ← Array.mem_toList_iff]
    have := sort_perm lt (hi - lo + 1) as.toVector lo hi w hlo hhi (by omega)
    rw [Vector.toList_toArray]
    exact this.mem_iff.trans (by simp)
  unfold Array.qsort
  split
  · exact Iff.rfl
  · exact key _ _ _ _ _

end

theorem mem_dedupFold (l : List Community) (acc : Array Community) (x : Community) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i hb
      have hc : c ∈ acc := by
        simp only [beq_iff_eq] at hb
        exact Array.mem_of_back? hb
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hc
          · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      rw [or_assoc]

theorem contains_ofArray (cs : Array Community) (c : Community) :
    (CommunitySet.ofArray cs).contains c = cs.contains c := by
  unfold CommunitySet.ofArray CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem]
  rw [← Array.foldl_toList, mem_dedupFold]
  simp [mem_qsort]

theorem contains_addComms (orig : CommunitySet) (L : Array Community) (c : Community) :
    (addComms orig L).contains c = (orig.contains c || L.contains c) := by
  unfold addComms
  rw [contains_ofArray]
  have := contains_ofArray L c
  simp only [CommunitySet.contains] at this ⊢
  rw [← this]
  apply Bool.eq_iff_iff.mpr
  simp [Array.contains_iff_mem]

end FatTree.Sol
