import LeanBatfish
import Lean

/-! # Membership in community sets built by `CommunitySet.ofArray`

`ofArray` sorts with `Array.qsort`, whose recursive helpers are private to the core library; their
equation lemmas are reached by name (`qsort_private%`). -/

namespace FatTree.Paths.K4.Comm
open LeanBatfish

open Lean Elab Term Meta in
/-- A constant private to `Init.Data.Array.QSort.Basic`. -/
elab "qsort_private% " s:ident : term => do
  mkConstWithFreshMVarLevels ((Name.mkNum `_private.Init.Data.Array.QSort.Basic 0) ++ s.getId)

theorem vswap_perm {α : Type} {n : Nat} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (as.swap i j).toArray.Perm as.toArray := by
  simp only [Vector.toArray_swap]
  exact Array.swap_perm (by simpa using hi) (by simpa using hj)

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ d (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k = d →
    ((qsort_private% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2.toArray.Perm as.toArray := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    rw [qsort_private% Array.qpartition.loop.eq_def]
    have : ¬ k < hi := by omega
    simp only [this, dite_false]
    exact vswap_perm _ _ _ _ _
  | succ d ih =>
    intro as i k ilo ik w hd
    rw [qsort_private% Array.qpartition.loop.eq_def]
    have h : k < hi := by omega
    simp only [h, dite_true]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (vswap_perm _ _ _ _ _)
    · exact ih _ _ _ _ _ _ (by omega)

theorem ite_swap_perm {α : Type} {n : Nat} (b : Prop) [Decidable b] (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (if b then as.swap i j hi hj else as).toArray.Perm as.toArray := by
  split
  · exact vswap_perm _ _ _ _ _
  · exact Array.Perm.refl _

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.toArray.Perm as.toArray := by
  unfold Array.qpartition
  refine (loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ rfl).trans ?_
  exact (ite_swap_perm _ _ _ _ _ _).trans ((ite_swap_perm _ _ _ _ _ _).trans (ite_swap_perm _ _ _ _ _ _))

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ d (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ d →
    ((qsort_private% Array.qsort.sort) lt as lo hi w hlo hhi).toArray.Perm as.toArray := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro as lo hi w hlo hhi hd
  rw [qsort_private% Array.qsort.sort.eq_def]
  split
  · rename_i h1
    split
    rename_i mid hmid as' hq
    have hp : as'.toArray.Perm as.toArray := by
      have := qpartition_perm as lt lo hi w hlo hhi
      rw [hq] at this; exact this
    split
    · exact hp
    · rename_i h2
      refine (ih (hi - (mid + 1)) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans ?_
      exact (ih (mid - lo) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans hp
  · exact Array.Perm.refl _

theorem qsort_perm {α : Type} (xs : Array α) (lt : α → α → Bool) : (xs.qsort lt).Perm xs := by
  unfold Array.qsort
  split
  · exact Array.Perm.refl _
  · exact sort_perm lt _ _ _ _ _ _ _ (Nat.le_refl _)

theorem mem_dedup_iff (xs : Array Community) (c : Community) :
    ∀ acc : Array Community,
    c ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔ c ∈ acc ∨ c ∈ xs := by
  intro acc
  rw [← Array.foldl_toList]
  have hx : c ∈ xs ↔ c ∈ xs.toList := Array.mem_toList_iff.symm
  rw [hx]
  induction xs.toList generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    refine (ih _).trans ?_
    split
    · rename_i h
      have : acc.back? = some a := by simpa using h
      have ha : a ∈ acc := Array.mem_of_back? this
      simp only [List.mem_cons, Array.mem_toList_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · subst h; exact Or.inl ha
        · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

/-- **Membership in `ofArray`**. -/
theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = true ↔ c ∈ xs := by
  simp only [CommunitySet.ofArray, CommunitySet.contains, Array.contains_iff_mem]
  rw [mem_dedup_iff]
  simp only [Array.not_mem_empty, false_or]
  exact (qsort_perm xs _).mem_iff

end FatTree.Paths.K4.Comm
