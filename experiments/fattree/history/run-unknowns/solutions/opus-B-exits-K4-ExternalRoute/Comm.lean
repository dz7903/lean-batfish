import LeanBatfishLib
import Lean

/-! # Membership in sorted community sets (`CommunitySet.ofArray` sorts with `Array.qsort`) -/

open Lean Elab Term Meta in
/-- The constant of a private declaration of a module of the core library (`Array.qsort`'s
recursion), by module and name, to state and prove that sorting permutes. Elaboration only;
it adds nothing to the environment. -/
elab "private_const% " m:str n:str : term => do
  let name := (Name.mkNum (`_private ++ m.getString.toName) 0) ++ n.getString.toName
  let ci ← getConstInfo name
  let us ← mkFreshLevelMVarsFor ci
  return mkConst name us

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ m (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k = m →
      ((private_const% "Init.Data.Array.QSort.Basic" "Array.qpartition.loop") lt lo hi hhi pivot
        as i k ilo ik w).2.Perm as := by
  intro m
  induction m with
  | zero =>
    intro as i k ilo ik w hm
    rw [private_const% "Init.Data.Array.QSort.Basic" "Array.qpartition.loop.eq_def"]
    rw [dif_neg (by omega)]
    exact Vector.swap_perm (by omega) (by omega)
  | succ m ih =>
    intro as i k ilo ik w hm
    rw [private_const% "Init.Data.Array.QSort.Basic" "Array.qpartition.loop.eq_def"]
    rw [dif_pos (by omega)]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    · exact ih _ _ _ _ _ _ (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  simp only
  refine (loop_perm lt lo hi hhi _ _ _ lo lo _ _ _ rfl).trans ?_
  split <;> split <;> split <;>
    first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm (by omega) (by omega)
    | exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    | exact ((Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))).trans (Vector.swap_perm (by omega) (by omega))

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ m (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ m →
      ((private_const% "Init.Data.Array.QSort.Basic" "Array.qsort.sort") lt as lo hi w hlo hhi).Perm as := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro as lo hi w hlo hhi hm
    rw [private_const% "Init.Data.Array.QSort.Basic" "Array.qsort.sort.eq_def"]
    split
    · rename_i h1
      have hp := qpartition_perm as lt lo hi w hlo hhi
      revert hp
      split
      rename_i mid hmid as' heq
      intro hp
      rw [heq] at hp
      split
      · exact hp
      · rename_i h2
        refine (ih (hi - (mid + 1)) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans ?_
        refine (ih (mid - lo) (by omega) _ _ _ _ _ _ (Nat.le_refl _)).trans ?_
        exact hp
    · exact Vector.Perm.refl _

theorem qsort_mem {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · rfl
  · rename_i h
    have hp := sort_perm lt _ as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega)
      (Nat.le_refl _)
    have := hp.mem_iff (a := x)
    simp only [Vector.mem_toArray_iff] at this ⊢
    simpa using this

namespace FatTree.Comm

open LeanBatfish

theorem mem_foldl_dedup {xs : List Community} :
    ∀ (acc : Array Community) (y : Community),
      y ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
        y ∈ acc ∨ y ∈ xs := by
  induction xs with
  | nil => intro acc y; simp
  | cons x xs ih =>
    intro acc y
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have hx : x ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact Or.inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl hx
          · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | rfl) | h) <;> simp_all
      · rintro (h | rfl | h) <;> simp_all

theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = xs.contains c := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only
  rw [← Array.foldl_toList]
  apply Bool.eq_iff_iff.mpr
  rw [Array.contains_iff_mem, Array.contains_iff_mem, mem_foldl_dedup]
  simp [qsort_mem]

theorem contains_filter (s : CommunitySet) (p : Community → Bool) (c : Community) :
    (s.filter p).contains c = (s.contains c && p c) := by
  unfold CommunitySet.filter CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem, Array.mem_filter, Bool.and_eq_true]

end FatTree.Comm
