import LeanBatfishLib

/-! Membership in `Array.qsort` and `CommunitySet.ofArray`: a copy of `qsort`, equal to it by definition, whose recursion can be named. -/

namespace Company.Trial.MyQ
def qpartition {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi := by omega)
    (hlo : lo < n := by omega) (hhi : hi < n := by omega) : {m : Nat // lo ≤ m ∧ m ≤ hi} × Vector α n :=
  let mid := (lo + hi) / 2
  let as  := if lt as[mid] as[lo] then as.swap lo mid else as
  let as  := if lt as[hi]  as[lo] then as.swap lo hi  else as
  let as  := if lt as[mid] as[hi] then as.swap mid hi else as
  let pivot := as[hi]
  let rec loop (as : Vector α n) (i k : Nat)
      (ilo : lo ≤ i := by omega) (ik : i ≤ k := by omega) (w : k ≤ hi := by omega) :=
    if h : k < hi then
      if lt as[k] pivot then
        loop (as.swap i k) (i+1) (k+1)
      else
        loop as i (k+1)
    else
      (⟨i, ilo, by omega⟩, as.swap i hi)
  loop as lo lo

def qsort (as : Array α) (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  let rec sort {n} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi := by omega)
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

theorem qp_eq : @Array.qpartition = @MyQ.qpartition := by
  with_unfolding_all rfl
theorem qsort_eq : @Array.qsort = @MyQ.qsort := by
  with_unfolding_all rfl
end Company.Trial.MyQ
namespace Company.Trial.MyQ
theorem loop_perm {n} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      (qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.Perm as := by
  intro as i k ilo ik w
  fun_induction qpartition.loop lt lo hi hhi pivot as i k ilo ik w with
  | case1 as i k _ _ _ h hlt ih => exact ih.trans (Vector.swap_perm (by omega) (by omega))
  | case2 as i k _ _ _ h hlt ih => exact ih
  | case3 as i k _ _ _ h => exact Vector.swap_perm (by omega) (by omega)

theorem qpartition_perm {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) : (qpartition as lt lo hi w hlo hhi).2.Perm as := by
  unfold qpartition
  refine (loop_perm _ _ _ _ _ _ _ _ _ _ _).trans ?_
  split <;> split <;> split <;>
    first
    | exact Vector.Perm.refl _
    | exact Vector.swap_perm (by omega) (by omega)
    | exact (Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))
    | exact ((Vector.swap_perm (by omega) (by omega)).trans (Vector.swap_perm (by omega) (by omega))).trans (Vector.swap_perm (by omega) (by omega))
theorem sort_perm (lt : α → α → Bool) : ∀ {n} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n), (qsort.sort lt as lo hi w hlo hhi).Perm as := by
  intro n as lo hi w hlo hhi
  fun_induction qsort.sort lt as lo hi w hlo hhi with
  | case1 as lo hi w hlo hhi h1 mid hmid as' hq h2 =>
    have := qpartition_perm as lt lo hi (by omega) hlo hhi
    rw [hq] at this; exact this
  | case2 as lo hi w hlo hhi h1 mid hmid as' hq h2 ih1 ih2 =>
    have := qpartition_perm as lt lo hi (by omega) hlo hhi
    rw [hq] at this
    rename_i hout
    exact hout.trans (ih1.trans this)
  | case3 => exact Vector.Perm.refl _

theorem mem_qsort {as : Array α} {lt : α → α → Bool} {x : α} (h : x ∈ as) : x ∈ Array.qsort as lt := by
  rw [qsort_eq]
  unfold qsort
  split
  · exact h
  · rw [Vector.mem_toArray_iff]
    refine (Vector.Perm.mem_iff (sort_perm _ _ _ _ _ _ _)).mpr ?_
    simpa using h
end Company.Trial.MyQ

namespace Company.Trial
open LeanBatfish

theorem mem_dedupFold {l : List Community} {acc : Array Community} {x : Community}
    (h : x ∈ acc ∨ x ∈ l) :
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · left; split
      · exact h
      · exact Array.mem_push_of_mem _ h
    · rcases List.mem_cons.mp h with rfl | h
      · left; split
        · rename_i hb
          have hb : acc.back? = some x := by simpa using hb
          rw [Array.back?_eq_getElem?] at hb
          exact Array.mem_of_getElem? hb
        · exact Array.mem_push_self
      · exact Or.inr h

theorem contains_ofArray {cs : Array Community} {x : Community} (h : x ∈ cs) :
    (CommunitySet.ofArray cs).contains x = true := by
  unfold CommunitySet.ofArray CommunitySet.contains
  simp only [Array.contains_iff_mem]
  rw [← Array.foldl_toList]
  exact mem_dedupFold (Or.inr (Array.mem_toList_iff.mpr (MyQ.mem_qsort h)))


theorem mem_dedupFold_rev {l : List Community} {acc : Array Community} {x : Community}
    (h : x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc) :
    x ∈ acc ∨ x ∈ l := by
  induction l generalizing acc with
  | nil => simpa using h
  | cons a as ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with h | h
    · split at h
      · exact Or.inl h
      · rcases Array.mem_push.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (by simp [h])
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem MyQ.mem_qsort_rev {as : Array α} {lt : α → α → Bool} {x : α} (h : x ∈ Array.qsort as lt) : x ∈ as := by
  rw [MyQ.qsort_eq] at h
  unfold MyQ.qsort at h
  split at h
  · exact h
  · rw [Vector.mem_toArray_iff] at h
    have := (Vector.Perm.mem_iff (MyQ.sort_perm lt as.toVector _ _ (by omega) (by omega) (by omega))).mp h
    simpa using this

theorem mem_of_contains_ofArray {cs : Array Community} {x : Community}
    (h : (CommunitySet.ofArray cs).contains x = true) : x ∈ cs := by
  unfold CommunitySet.ofArray CommunitySet.contains at h
  simp only [Array.contains_iff_mem] at h
  rw [← Array.foldl_toList] at h
  rcases mem_dedupFold_rev h with h | h
  · simp at h
  · exact MyQ.mem_qsort_rev (Array.mem_toList_iff.mp h)

end Company.Trial
