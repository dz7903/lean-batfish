import LeanBatfish

/-!
# Membership in community sets

`CommunitySet.ofArray` sorts with `Array.qsort` and removes adjacent duplicates; it keeps
exactly the members of the array.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish

/-- A constant of `Init.Data.Array.QSort.Basic` that the module keeps private (the `let rec`
functions of `Array.qsort` and their equations), by name. It only builds the term. -/
scoped elab "qsort_private% " id:ident : term => do
  let n := Lean.mkPrivateNameCore `Init.Data.Array.QSort.Basic id.getId
  let some c := (← Lean.getEnv).find? n | Lean.throwError "unknown private constant {n}"
  return Lean.mkConst n (← c.levelParams.mapM fun _ => Lean.Meta.mkFreshLevelMVar)

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = m →
      ((qsort_private% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w :
        {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n).2.Perm as := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro as i k ilo ik w hm
  rw [qsort_private% Array.qpartition.loop.eq_def]
  by_cases h : k < hi
  · simp only [h, ↓reduceDIte]
    split
    · exact (ih (hi - (k+1)) (by omega) _ _ _ _ _ _ rfl).trans (Vector.swap_perm (by omega) (by omega))
    · exact ih (hi - (k+1)) (by omega) _ _ _ _ _ _ rfl
  · simp only [h, ↓reduceDIte]
    exact Vector.swap_perm (by omega) (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  refine (qpartition_loop_perm lt lo hi hhi _ _ _ _ _ _ _ _ rfl).trans ?_
  have h1 : ∀ (c : Bool) (xs : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n),
      (if c then xs.swap i j else xs).Perm xs := by
    intro c xs i j hi hj; cases c
    · exact Vector.Perm.refl _
    · exact Vector.swap_perm hi hj
  exact (h1 _ _ _ _ (by omega) (by omega)).trans ((h1 _ _ _ _ (by omega) (by omega)).trans
    (h1 _ _ _ _ (by omega) (by omega)))

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (m : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo = m → ((qsort_private% Array.qsort.sort) lt as lo hi w hlo hhi : Vector α n).Perm as := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro as lo hi w hlo hhi hm
  rw [qsort_private% Array.qsort.sort.eq_def]
  by_cases h₁ : lo < hi
  · simp only [h₁, ↓reduceDIte]
    have hp := qpartition_perm as lt lo hi w hlo hhi
    revert hp
    rcases Array.qpartition as lt lo hi w hlo hhi with ⟨⟨mid, hmid⟩, as'⟩
    intro hp
    simp only at hp ⊢
    split
    · exact hp
    · rename_i h₂
      exact (ih (hi - (mid+1)) (by omega) _ _ _ _ _ _ rfl).trans
        ((ih (mid - lo) (by omega) _ _ _ _ _ _ rfl).trans hp)
  · simp only [h₁, ↓reduceDIte]; exact Vector.Perm.refl _

theorem mem_qsort {α : Type} (xs : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ xs.qsort lt ↔ x ∈ xs := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · rename_i h
    have := qsort_sort_perm lt _ xs.toVector (min 0 (xs.size - 1))
      (max (min 0 (xs.size - 1)) (min (xs.size - 1) (xs.size - 1))) (by omega) (by omega)
      (by omega) rfl
    have h2 := (Vector.perm_iff_toArray_perm.mp this)
    simpa using h2.mem_iff

theorem mem_dedupAdj (l : List Community) (acc : Array Community) (x : Community) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have : acc.back? = some a := by simpa using h
      have ha : a ∈ acc := by
        rw [Array.back?_eq_getElem?] at this
        exact Array.mem_of_getElem? this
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

theorem contains_ofArray (cs : Array Community) (c : Community) :
    (CommunitySet.ofArray cs).contains c = true ↔ c ∈ cs := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only [Array.contains_iff_mem]
  rw [← Array.foldl_toList, mem_dedupAdj]
  simp [mem_qsort]

end FatTree.Exits.K40.Sol
