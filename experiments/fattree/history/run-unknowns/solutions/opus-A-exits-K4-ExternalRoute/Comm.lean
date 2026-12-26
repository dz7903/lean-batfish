import LeanBatfish

/-! # Membership in community sets (`CommunitySet.ofArray` sorts with `Array.qsort`, a permutation) -/

namespace FatTreeProof
open Lean Elab Term Meta

def privQ (s : List String) : Name :=
  s.foldl Name.mkStr (Name.mkNum (`_private.Init.Data.Array.QSort.Basic) 0)

elab "sortEqDef%" : term => return mkConst (privQ ["Array", "qsort", "sort", "eq_def"]) [Level.zero]
elab "loopEqDef%" : term => return mkConst (privQ ["Array", "qpartition", "loop", "eq_def"]) [Level.zero]
elab "qsSort%" : term => return mkConst (privQ ["Array", "qsort", "sort"]) [Level.zero]
elab "qpLoop%" : term => return mkConst (privQ ["Array", "qpartition", "loop"]) [Level.zero]

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (m : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi), hi - k < m →
    (qpLoop% lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro as i k ilo ik w hm
    rw [loopEqDef%]
    split
    · split
      · exact (ih _ _ _ _ _ _ (by omega)).trans (Vector.swap_perm _ _)
      · exact ih _ _ _ _ _ _ (by omega)
    · exact Vector.swap_perm (by omega) (by omega)

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : (Array.qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold Array.qpartition
  dsimp only
  refine (loop_perm lt lo hi hhi _ (hi - lo + 1) _ lo lo _ _ _ (by omega)).trans ?_
  split <;> split <;> split <;>
    first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm _ _
    | exact (Vector.swap_perm _ _).trans (Vector.swap_perm _ _)
    | exact ((Vector.swap_perm _ _).trans (Vector.swap_perm _ _)).trans (Vector.swap_perm _ _)

theorem sort_perm {α : Type} (lt : α → α → Bool) {n : Nat} : ∀ (m : Nat) (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), hi - lo < m → (qsSort% lt as lo hi w hlo hhi).Perm as := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro as lo hi w hlo hhi hm
    rw [sortEqDef%]
    split
    · split
      rename_i mid hmid as' heq
      have hp : as'.Perm as := by
        have := qpartition_perm as lt lo hi w hlo hhi
        rw [heq] at this; exact this
      split
      · exact hp
      · rename_i h2
        exact (ih _ _ _ _ _ _ (by omega)).trans ((ih _ _ _ _ _ _ (by omega)).trans hp)
    · exact Vector.Perm.refl _

theorem mem_qsort {α : Type} (lt : α → α → Bool) (as : Array α) (x : α) : x ∈ as.qsort lt ↔ x ∈ as := by
  unfold Array.qsort
  split
  · exact Iff.rfl
  · dsimp only
    have := sort_perm lt (as.size + 1) as.toVector (min 0 (as.size - 1)) (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega) (by omega)
    have h2 := this.mem_iff (a := x)
    simpa using h2

open LeanBatfish

theorem mem_ofArray (cs : Array Community) (c : Community) :
    c ∈ (CommunitySet.ofArray cs).toArray ↔ c ∈ cs := by
  unfold CommunitySet.ofArray
  dsimp only
  rw [← mem_qsort (fun a b => decide (a.toInt < b.toInt)) cs c]
  generalize cs.qsort (fun a b => decide (a.toInt < b.toInt)) = xs
  rw [← Array.foldl_toList]
  suffices ∀ (l : List Community) (acc : Array Community),
      c ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔ c ∈ acc ∨ c ∈ l by
    rw [this]; simp
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have : acc.back? = some a := by simpa using h
      have ha : a ∈ acc := by
        rw [Array.back?_eq_some_iff] at this
        obtain ⟨ys, hys⟩ := this
        rw [hys]; simp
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
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem contains_ofArray (cs : Array Community) (c : Community) :
    (CommunitySet.ofArray cs).contains c = cs.contains c := by
  unfold CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem]
  exact mem_ofArray cs c

theorem contains_union (a b : CommunitySet) (c : Community) :
    (a.union b).contains c = (a.contains c || b.contains c) := by
  unfold CommunitySet.union
  rw [contains_ofArray]
  simp [CommunitySet.contains, Array.contains_append]

end FatTreeProof
