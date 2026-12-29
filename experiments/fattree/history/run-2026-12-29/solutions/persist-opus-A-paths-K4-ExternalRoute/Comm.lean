import LeanBatfish
namespace FT
set_option linter.unusedVariables false
@[inline]
def qpartition' {α : Type u} {n} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi := by omega)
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

@[inline] def qsort' {α : Type u} (as : Array α) (lt : α → α → Bool := by exact (· < ·))
    (lo := 0) (hi := as.size - 1) : Array α :=
  let rec @[specialize] sort {n} (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi := by omega)
      (hlo : lo < n := by omega) (hhi : hi < n := by omega) :=
    if h₁ : lo < hi then
      let ⟨⟨mid, hmid⟩, as⟩ := qpartition' as lt lo hi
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

theorem qsort_eq {α : Type} (as : Array α) (lt : α → α → Bool) : as.qsort lt = qsort' as lt := by
  unfold Array.qsort qsort'
  with_unfolding_all rfl

theorem vswap_mem {α : Type} {n : Nat} (as : Vector α n) (i j : Nat) (hi : i < n) (hj : j < n) (x : α) :
    x ∈ (as.swap i j hi hj).toArray ↔ x ∈ as.toArray := by
  rw [Vector.toArray_swap]; exact (Array.swap_perm _ _).mem_iff

theorem loop_mem {α : Type} {n : Nat} (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) (x : α),
      x ∈ (qpartition'.loop lt lo hi hhi pivot as i k ilo ik w).2.toArray ↔ x ∈ as.toArray := by
  intro as i k ilo ik w
  induction as, i, k, ilo, ik, w using qpartition'.loop.induct lt lo hi hhi pivot with
  | case1 as i k ilo ik w h hlt ih =>
    intro x; rw [qpartition'.loop]; simp only [h, ↓reduceDIte, hlt, ↓reduceIte]; rw [ih, vswap_mem]
  | case2 as i k ilo ik w h hlt ih =>
    intro x; rw [qpartition'.loop]; simp only [h, ↓reduceDIte, hlt]; simpa using ih x
  | case3 as i k ilo ik w h =>
    intro x; rw [qpartition'.loop]; simp only [h, ↓reduceDIte]; rw [vswap_mem]

theorem qpartition_mem {α : Type} {n : Nat} (as : Vector α n) (lt : α → α → Bool) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) (x : α) :
    x ∈ (qpartition' as lt lo hi w hlo hhi).2.toArray ↔ x ∈ as.toArray := by
  unfold qpartition'
  simp only
  rw [loop_mem]
  split <;> split <;> split <;> simp only [vswap_mem]

theorem sort_mem {α : Type} (lt : α → α → Bool) {n : Nat} :
    ∀ (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (x : α),
      x ∈ (qsort'.sort lt as lo hi w hlo hhi).toArray ↔ x ∈ as.toArray := by
  intro as lo hi w hlo hhi
  induction as, lo, hi, w, hlo, hhi using qsort'.sort.induct lt with
  | case1 as lo hi w hlo hhi h mid hmid as1 hq hge =>
    intro x; rw [qsort'.sort]; simp only [h, ↓reduceDIte, hq, hge]
    rw [← qpartition_mem as lt lo hi w hlo hhi x, hq]
  | case2 as lo hi w hlo hhi h mid hmid as1 hq hge ih1 _ ih2 =>
    intro x; rw [qsort'.sort]; simp only [h, ↓reduceDIte, hq, hge]
    rw [ih2, ih1, ← qpartition_mem as lt lo hi w hlo hhi x, hq]
  | case3 as lo hi w hlo hhi h =>
    intro x; rw [qsort'.sort]; simp only [h, ↓reduceDIte]

theorem qsort_mem {α : Type} (as : Array α) (lt : α → α → Bool) (x : α) : x ∈ as.qsort lt ↔ x ∈ as := by
  rw [qsort_eq]
  unfold qsort'
  split
  · rfl
  · simp only
    rw [sort_mem]
    try simp

theorem mem_dedupFold {α : Type} [DecidableEq α] : ∀ (l : List α) (acc : Array α) (x : α),
    x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔ x ∈ acc ∨ x ∈ l := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro acc x
    simp only [List.foldl_cons]
    rw [ih]
    split
    · rename_i h
      have : a ∈ acc := by
        simp at h
        exact Array.mem_of_back? h
      simp; grind
    · simp; grind

open LeanBatfish in
theorem mem_ofArray (xs : Array Community) (c : Community) :
    c ∈ (CommunitySet.ofArray xs).toArray ↔ c ∈ xs := by
  unfold CommunitySet.ofArray
  simp only
  rw [← Array.foldl_toList, mem_dedupFold]
  simp [qsort_mem]

open LeanBatfish in
theorem contains_ofArray (xs : Array Community) (c : Community) :
    (CommunitySet.ofArray xs).contains c = xs.contains c := by
  unfold CommunitySet.contains
  apply Bool.eq_iff_iff.mpr
  simp only [Array.contains_iff_mem]
  exact mem_ofArray xs c

end FT
