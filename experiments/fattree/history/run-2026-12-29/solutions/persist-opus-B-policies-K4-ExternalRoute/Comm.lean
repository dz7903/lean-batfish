import LeanBatfish

/-!
# Membership in community sets

`CommunitySet.ofArray` sorts (`Array.qsort`) and removes duplicates; it keeps exactly the members.
The quicksort's helpers are private to the core library; a copy is definitionally equal to it.
-/

namespace Trial.MyQ
@[inline]
def qpartition {α} {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi := by omega)
    (hlo : lo < n := by omega) (hhi : hi < n := by omega) : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n :=
  let mid := (lo + hi) / 2
  let as  := if lt as[mid] as[lo] then as.swap lo mid else as
  let as  := if lt as[hi]  as[lo] then as.swap lo hi  else as
  let as  := if lt as[mid] as[hi] then as.swap mid hi else as
  let pivot := as[hi]
  let rec @[specialize] loop (as : Vector α n) (i k : Nat)
      (ilo : lo ≤ i := by omega) (ik : i ≤ k := by omega) (w : k ≤ hi := by omega) :=
    if h : k < hi then
      if lt as[k] pivot then
        loop (as.swap i k) (i+1) (k+1)
      else
        loop as i (k+1)
    else
      (⟨i, ilo, by omega⟩, as.swap i hi)
  loop as lo lo

@[inline] def qsort {α} (as : Array α) (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  let rec @[specialize] sort {n} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi := by omega)
      (hlo : lo < n := by omega) (hhi : hi < n := by omega) :=
    if h₁ : lo < hi then
      let ⟨⟨mid, hmid⟩, as⟩ := qpartition as lt lo hi
      if h₂ : mid ≥ hi then
        as
      else
        sort (sort as lo mid) (mid+1) hi
    else as
  if h : as.size = 0 then
    as
  else
    let lo := min lo (as.size - 1)
    let hi := max lo (min hi (as.size - 1))
    sort as.toVector lo hi |>.toArray

set_option smartUnfolding false in
theorem qsort_eq {α} (as : Array α) (lt : α → α → Bool) : Array.qsort as lt = qsort as lt := by
  unfold Array.qsort qsort
  with_unfolding_all rfl
end Trial.MyQ

namespace Trial.MyQ

theorem loop_perm {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
    (qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro as i k ilo ik w
  induction as, i, k, ilo, ik, w using qpartition.loop.induct (lt := lt) (lo := lo) (hi := hi)
    (hhi := hhi) (pivot := pivot) with
  | case1 as i k ilo ik w h hlt ih =>
    rw [qpartition.loop]; simp only [h, ↓reduceDIte, hlt, ↓reduceIte]
    exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 as i k ilo ik w h hlt ih =>
    rw [qpartition.loop]; simp only [h, ↓reduceDIte, hlt]
    exact ih
  | case3 as i k ilo ik w h =>
    rw [qpartition.loop]; simp only [h, ↓reduceDIte]
    exact Vector.swap_perm (by omega) (by omega)

end Trial.MyQ

namespace Trial.MyQ

theorem qpartition_perm {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) : (qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold qpartition
  simp only
  refine (loop_perm lt lo hi hhi _ _ lo lo _ _ _).trans ?_
  split
  · split
    · split
      · exact ((Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))).trans
          (Vector.swap_perm (by omega) (by omega))
      · exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    · split
      · exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
      · exact Vector.swap_perm (by omega) (by omega)
  · split
    · split
      · exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
      · exact Vector.swap_perm (by omega) (by omega)
    · split
      · exact Vector.swap_perm (by omega) (by omega)
      · exact Vector.Perm.refl _

theorem sort_perm {α : Type} (lt : α → α → Bool) : ∀ {n : Nat} (as : Vector α n) (lo hi : Nat)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n), (qsort.sort lt as lo hi w hlo hhi).Perm as := by
  intro n as lo hi w hlo hhi
  induction as, lo, hi, w, hlo, hhi using qsort.sort.induct (lt := lt) with
  | case1 as lo hi w hlo hhi h1 mid hmid as' hq h2 =>
    rw [qsort.sort]; simp only [h1, ↓reduceDIte, hq, h2]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this; exact this
  | case2 as lo hi w hlo hhi h1 mid hmid as' hq h2 ih1 ih2 =>
    rw [qsort.sort]; simp only [h1, ↓reduceDIte, hq, h2]
    have := qpartition_perm as lt lo hi w hlo hhi
    rw [hq] at this
    rename_i ihx
    exact ihx.trans (ih1.trans this)
  | case3 as lo hi w hlo hhi h1 =>
    rw [qsort.sort]; simp only [h1, ↓reduceDIte]
    exact Vector.Perm.refl _

end Trial.MyQ

namespace Trial.MyQ

theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool) : (qsort as lt).Perm as := by
  unfold qsort
  split
  · exact Array.Perm.refl _
  · simp only
    have := sort_perm lt as.toVector (min 0 (as.size - 1)) (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1)))
      (by omega) (by omega) (by omega)
    exact (Vector.perm_iff_toArray_perm.mp this)

end Trial.MyQ

namespace Trial

open LeanBatfish

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] (c : α) : ∀ (l : List α) (acc : Array α),
    c ∈ l.foldl (fun acc x => if acc.back? == some x then acc else acc.push x) acc ↔ c ∈ acc ∨ c ∈ l
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    rw [mem_dedup c xs]
    split
    · rename_i h
      simp only [beq_iff_eq] at h
      have hx : x ∈ acc := by
        rw [Array.back?_eq_some_iff] at h
        obtain ⟨ys, hys⟩ := h
        rw [hys]; simp
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact Or.inl hx
          · exact Or.inr h1
    · simp only [Array.mem_push, List.mem_cons]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1

theorem mem_ofArray (cs : Array Community) (c : Community) :
    (CommunitySet.ofArray cs).contains c = cs.contains c := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, MyQ.qsort_eq]
  rw [← Array.foldl_toList, mem_dedup c _ #[]]
  simp only [Array.not_mem_empty, false_or, Array.mem_toList_iff]
  exact (MyQ.qsort_perm cs _).mem_iff

end Trial
