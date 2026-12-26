import Lean
import LeanBatfish

/-!
# Quicksort permutes its input

The core library defines `Array.qsort` with private helpers and states no lemma about it.
The terms below only *name* those private helpers (no declaration is added and nothing is
evaluated), so that their equation lemmas can be used: `Array.qsort` is a permutation, hence
`CommunitySet.ofArray` keeps exactly the communities of its input (`contains_ofArray`).
-/

namespace FatTree.Exits.K20.Trial

open Lean Elab Term Meta

/-- A private constant of the core library's quicksort (`Init.Data.Array.QSort.Basic`),
named by its full private name. -/
def qsortPrivate (s : Name) : TermElabM Expr := do
  let n := Name.mkNum `_private.Init.Data.Array.QSort.Basic 0 ++ s
  let some ci := (← getEnv).find? n | throwError "no {n}"
  return mkConst n (ci.levelParams.map fun _ => Level.zero)

elab "qsort_sort%" : term => qsortPrivate `Array.qsort.sort
elab "qsort_sort_eq%" : term => qsortPrivate `Array.qsort.sort.eq_def
elab "qpart_loop%" : term => qsortPrivate `Array.qpartition.loop
elab "qpart_loop_eq%" : term => qsortPrivate `Array.qpartition.loop.eq_def


theorem vswap_perm {α} {n} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) :
    (as.swap i j hi hj).toArray.Perm as.toArray :=
  Vector.perm_iff_toArray_perm.mp (Vector.swap_perm hi hj)

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k ≤ m →
    ((qpart_loop%) lt lo hi hhi pivot as i k ilo ik w).2.toArray.Perm as.toArray := by
  intro m
  induction m with
  | zero =>
    intro as i k ilo ik w hm
    rw [qpart_loop_eq%]
    rw [dif_neg (by omega)]
    exact vswap_perm _ _ _ (by omega) hhi
  | succ m ih =>
    intro as i k ilo ik w hm
    rw [qpart_loop_eq%]
    split
    · split
      · exact (ih _ _ _ _ _ _ (by omega)).trans (vswap_perm _ _ _ (by omega) (by omega))
      · exact ih _ _ _ _ _ _ (by omega)
    · exact vswap_perm _ _ _ (by omega) hhi

theorem qpartition_perm' {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.toArray.Perm as.toArray := by
  unfold Array.qpartition
  refine (loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ (Nat.le_refl _)).trans ?_
  have hs : ∀ {m : Nat} (bs : Vector α m) (c : Bool) (i j : Nat) (hi : i < m) (hj : j < m),
      (if c then bs.swap i j hi hj else bs).toArray.Perm bs.toArray := by
    intro m bs c i j hi hj; split
    · exact vswap_perm _ _ _ _ _
    · exact Array.Perm.refl _
  exact (hs _ _ _ _ _ _).trans ((hs _ _ _ _ _ _).trans (hs _ _ _ _ _ _))

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (m : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
    hi - lo ≤ m → ((qsort_sort%) lt as lo hi w hlo hhi).toArray.Perm as.toArray := by
  intro m
  induction m with
  | zero =>
    intro as lo hi w hlo hhi hm
    rw [qsort_sort_eq%, dif_neg (by omega)]
  | succ m ih =>
    intro as lo hi w hlo hhi hm
    rw [qsort_sort_eq%]
    split
    · rename_i h₁
      have hq := qpartition_perm' as lt lo hi w hlo hhi
      split
      · rename_i mid hmid bs heq
        rw [heq] at hq
        split
        · exact hq
        · rename_i h₂
          refine (ih _ _ _ _ _ _ (by omega)).trans ((ih _ _ _ _ _ _ (by omega)).trans hq)
    · exact Array.Perm.refl _

theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · simp only []
    exact (sort_perm lt _ _ _ _ _ _ _ (Nat.le_refl _)).mem_iff

open LeanBatfish

theorem mem_dedupFold {acc : Array Community} {l : List Community} {x : Community} :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have hc : c ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl hc
          · exact .inr h
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h

/-- **`CommunitySet.ofArray` keeps exactly its input.** -/
theorem contains_ofArray (cs : Array Community) (c : Community) :
    (CommunitySet.ofArray cs).contains c = true ↔ c ∈ cs := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only [Array.contains_iff_mem]
  rw [← Array.foldl_toList, mem_dedupFold]
  simp [Array.mem_toList_iff, mem_qsort]

theorem contains_union (a b : CommunitySet) (c : Community) :
    (CommunitySet.union a b).contains c = (a.contains c || b.contains c) := by
  rw [Bool.eq_iff_iff]
  unfold CommunitySet.union
  rw [contains_ofArray]
  simp [CommunitySet.contains, Array.contains_iff_mem]

end FatTree.Exits.K20.Trial
