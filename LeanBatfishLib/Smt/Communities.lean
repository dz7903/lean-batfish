import LeanBatfish
import LeanBatfishLib.Smt.Private

/-!
# Community sets by membership

The verification conditions see a route's communities only through membership of the
communities the configurations name (`cs.contains c` for a literal `c`). These lemmas compute
membership through what policies and BGP do to community sets: union with literal sets
(Batfish sorts and deduplicates the result with `qsort`), filters, the empty set. What is left
are atoms `cs.contains c` for the communities of the route a policy started from, which the
solver treats as uninterpreted Boolean values.
-/

namespace LeanBatfish.Smt

open LeanBatfish

/-! ## `qsort` permutes -/

theorem qpartition_loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat)
    (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = m → ((private% Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2.Perm as
  | m, as, i, k, ilo, ik, w, hm => by
    private_unfold Array.qpartition.loop
    by_cases h : k < hi
    · simp only [h, ↓reduceDIte]
      split
      · exact (qpartition_loop_perm lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl).trans
          (Vector.swap_perm _ _)
      · exact qpartition_loop_perm lt lo hi hhi pivot (hi - (k + 1)) _ _ _ _ _ _ rfl
    · simp only [h, ↓reduceDIte]
      exact Vector.swap_perm _ _
termination_by m => m
decreasing_by all_goals omega

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  dsimp only
  refine (qpartition_loop_perm lt lo hi hhi _ _ _ lo lo _ _ w rfl).trans ?_
  have step : ∀ (c : Bool) (x : Vector α n) (i j : Nat) (hi' : i < n) (hj : j < n),
      (if c = true then x.swap i j hi' hj else x).Perm x := by
    intro c x i j hi' hj
    split
    · exact Vector.swap_perm _ _
    · exact Vector.Perm.refl _
  exact ((step _ _ _ _ _ _).trans (step _ _ _ _ _ _)).trans (step _ _ _ _ _ _)

theorem qsort_sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (m : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo = m → ((private% Array.qsort.sort) lt as lo hi w hlo hhi).Perm as
  | m, as, lo, hi, w, hlo, hhi, hm => by
    private_unfold Array.qsort.sort
    by_cases h₁ : lo < hi
    · simp only [h₁, ↓reduceDIte]
      have hp := qpartition_perm as lt lo hi w hlo hhi
      revert hp
      rcases Array.qpartition as lt lo hi w hlo hhi with ⟨⟨mid, hmid⟩, as'⟩
      intro hp
      dsimp only at hp ⊢
      split
      · exact hp
      · rename_i h₂
        have ih1 := qsort_sort_perm lt (mid - lo) as' lo mid hmid.1 hlo (by omega) rfl
        exact ((qsort_sort_perm lt (hi - (mid + 1)) _ (mid + 1) hi (by omega) (by omega) hhi
          rfl).trans ih1).trans hp
    · simp only [h₁, ↓reduceDIte]
      exact Vector.Perm.refl _
termination_by m => m
decreasing_by all_goals omega

theorem mem_qsort {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) :
    x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · dsimp only
    rw [Vector.mem_toArray_iff]
    exact (Vector.Perm.mem_iff (qsort_sort_perm lt _ _ _ _ _ _ _ rfl)).trans (by simp)

/-! ## Membership in community sets -/

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (acc : Array α) (x : α) :
    x ∈ xs.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔
      x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    split
    · rename_i h
      have hy : y ∈ acc := by
        simp only [beq_iff_eq] at h
        exact Array.mem_of_back? h
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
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

end LeanBatfish.Smt

namespace LeanBatfish.CommunitySet

open LeanBatfish.Smt

theorem contains_iff (s : CommunitySet) (c : Community) : s.contains c = true ↔ c ∈ s.toArray := by
  simp [contains]

theorem contains_ofArray (cs : Array Community) (c : Community) :
    (ofArray cs).contains c = cs.contains c := by
  apply Bool.eq_iff_iff.mpr
  rw [contains_iff]
  simp only [ofArray, ← Array.foldl_toList, Array.contains_iff_mem]
  rw [mem_dedup]
  simp [mem_qsort]

theorem contains_union (a b : CommunitySet) (c : Community) :
    (a.union b).contains c = (a.contains c || b.contains c) := by
  rw [union, contains_ofArray]
  simp [contains]

theorem contains_filter (s : CommunitySet) (p : Community → Bool) (c : Community) :
    (s.filter p).contains c = (s.contains c && p c) := by
  apply Bool.eq_iff_iff.mpr
  simp [filter, contains_iff, Array.mem_filter]

theorem contains_empty (c : Community) : ({} : CommunitySet).contains c = false := by
  simp [contains]

theorem contains_mk_empty (c : Community) : (⟨#[]⟩ : CommunitySet).contains c = false := by
  simp [contains]

end LeanBatfish.CommunitySet
