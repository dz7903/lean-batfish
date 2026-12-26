import LeanBatfish.Semantics.Route
import Lean

/-!
# Quicksort permutes

`Array.qsort` returns a permutation of its input, so it keeps the members
(`mem_qsort`). Community sets are sorted with it (`CommunitySet.ofArray`).

The recursive helpers of `Array.qsort` (`qsort.sort`, `qpartition.loop`) are private to the
core library; `privConst%` and `unfold_private` refer to them by the end of their names.
-/

namespace FatTreeProof

open Lean Elab Term Meta Tactic

def findPrivate (suffix : String) : MetaM Name := do
  let env ← getEnv
  let cands := env.constants.toList.filterMap fun (n, _) =>
    if n.isInternal && (toString n).endsWith suffix then some n else none
  match cands with
  | [n] => return n
  | _ => throwError "no unique private constant ending in {suffix}: {cands}"

elab "privConst% " s:str : term => do
  let n ← findPrivate s.getString
  let info ← getConstInfo n
  let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  return mkConst n us

elab "unfold_private " s:str : tactic => do
  let n ← findPrivate s.getString
  liftMetaTactic fun g => do
    let g' ← Lean.Meta.unfoldTarget g n
    return [g']


theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n)
    (pivot : α) : ∀ d (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = d →
      Vector.Perm ((privConst% "Array.qpartition.loop") lt lo hi hhi pivot as i k ilo ik w).2 as := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    unfold_private "Array.qpartition.loop"
    rw [dif_neg (by omega)]
    exact Vector.swap_perm (by omega) (by omega)
  | succ d ih =>
    intro as i k ilo ik w hd
    unfold_private "Array.qpartition.loop"
    rw [dif_pos (by omega)]
    split
    · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    · exact ih _ _ _ _ _ _ (by omega)

theorem ite_swap_perm {α : Type} {n : Nat} {c : Prop} [Decidable c] (as : Vector α n) {i j : Nat}
    (hi : i < n) (hj : j < n) : Vector.Perm (if c then as.swap i j hi hj else as) as := by
  split
  · exact Vector.swap_perm hi hj
  · exact Vector.Perm.refl _

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Vector.Perm (Array.qpartition as lt lo hi w hlo hhi).2 as := by
  unfold Array.qpartition
  simp only
  refine (loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ rfl).trans ?_
  refine (ite_swap_perm _ _ _).trans ?_
  refine (ite_swap_perm _ _ _).trans ?_
  exact ite_swap_perm _ _ _

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} : ∀ d (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo ≤ d →
    Vector.Perm ((privConst% "Array.qsort.sort") lt as lo hi w hlo hhi) as := by
  intro d
  induction d with
  | zero =>
    intro as lo hi w hlo hhi hd
    unfold_private "Array.qsort.sort"
    rw [dif_neg (by omega)]
  | succ d ih =>
    intro as lo hi w hlo hhi hd
    unfold_private "Array.qsort.sort"
    split
    · have hq := qpartition_perm as lt lo hi w hlo hhi
      generalize Array.qpartition as lt lo hi w hlo hhi = q at hq ⊢
      obtain ⟨⟨mid, hmid⟩, as'⟩ := q
      simp only at hq ⊢
      split
      · exact hq
      · refine (ih _ _ _ _ _ _ (by omega)).trans ((ih _ _ _ _ _ _ (by omega)).trans hq)
    · exact Vector.Perm.refl _

theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · rename_i hne
    have hp := sort_perm lt as.size as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega) (by omega)
    have := (Vector.Perm.mem_iff (a := x) hp)
    simpa [Vector.mem_toArray_iff] using this

theorem mem_foldl_dedup {α : Type} [DecidableEq α] (l : List α) (acc : Array α) (x : α) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have ha : a ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl ha
        · exact Or.inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

end FatTreeProof

namespace LeanBatfish.CommunitySet

theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = true ↔ c ∈ xs := by
  simp only [CommunitySet.ofArray, CommunitySet.contains, Array.contains_iff_mem]
  rw [← Array.foldl_toList, FatTreeProof.mem_foldl_dedup]
  simp [FatTreeProof.mem_qsort]

end LeanBatfish.CommunitySet
