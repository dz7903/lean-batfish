import experiments.fattree.runs.trial.Deriv

/-!
# Unanchored matching by derivatives

`mrun` reads a string one character at a time, keeping the derivatives of the matches begun so far
and whether one has ended; `find_iff_mrun`: it decides `Regex.find` on strings of digits and
spaces, for simple regexes.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish

/-- Insert without duplicates. -/
def insertNew (x : Regex) (l : List Regex) : List Regex := if l.contains x then l else x :: l

def canon (l : List Regex) : List Regex := l.foldr insertNew []

theorem mem_insertNew (x y : Regex) (l : List Regex) : x ∈ insertNew y l ↔ x = y ∨ x ∈ l := by
  unfold insertNew
  split
  · rename_i h
    constructor
    · exact Or.inr
    · rintro (rfl | h')
      · exact List.contains_iff_mem.mp h
      · exact h'
  · exact List.mem_cons

theorem mem_canon (x : Regex) : ∀ l : List Regex, x ∈ canon l ↔ x ∈ l
  | [] => by simp [canon]
  | y :: l => by
    have ih := mem_canon x l
    simp only [canon, List.foldr_cons] at ih ⊢
    rw [mem_insertNew, ih, List.mem_cons]

structure MS where
  found : Bool
  ds : List Regex
  deriving DecidableEq

def mstep (r : Regex) (m : MS) (c : Char) (first : Bool) : MS :=
  { found := m.found || (r :: m.ds).any (nullable first false)
    ds := canon ((r :: m.ds).flatMap (pder c first)) }

def mfinal (r : Regex) (m : MS) (first : Bool) : Bool :=
  m.found || (r :: m.ds).any (nullable first true)

/-- What the state says after `k` characters of `s`. -/
def MInv (s : Array Char) (r : Regex) (k : Nat) (m : MS) : Prop :=
  (m.found = true ↔ ∃ i j, i ≤ j ∧ j < k ∧ Sem s r i j) ∧
  (∀ d ∈ m.ds, Prod d = true) ∧
  (∀ j, k ≤ j → ((∃ i < k, Sem s r i j) ↔ ∃ d ∈ m.ds, Sem s d k j))

theorem minv_zero (s : Array Char) (r : Regex) : MInv s r 0 ⟨false, []⟩ := by
  refine ⟨?_, by simp, ?_⟩
  · simp
  · intro j _; simp

theorem minv_step {s : Array Char} (hs : DigSp s) {r : Regex} (hr : Prod r = true) {k : Nat}
    (hk : k < s.size) {m : MS} (h : MInv s r k m) : MInv s r (k + 1) (mstep r m s[k] (k == 0)) := by
  obtain ⟨hf, hp, hd⟩ := h
  have hall : ∀ d ∈ r :: m.ds, Prod d = true := by
    intro d hd'; rcases List.mem_cons.mp hd' with rfl | hd'
    · exact hr
    · exact hp d hd'
  have hnk : (k == s.size) = false := by simp; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [mstep, Bool.or_eq_true, List.any_eq_true]
    rw [hf]
    constructor
    · rintro (⟨i, j, h1, h2, h3⟩ | ⟨d, hd', hn⟩)
      · exact ⟨i, j, h1, by omega, h3⟩
      · have hn' : Sem s d k k := (nullable_iff hs d (hall d hd') k).mpr (by rw [hnk]; exact hn)
        rcases List.mem_cons.mp hd' with rfl | hd'
        · exact ⟨k, k, Nat.le_refl _, by omega, hn'⟩
        · obtain ⟨i, hi, hsem⟩ := (hd k (Nat.le_refl _)).mpr ⟨d, hd', hn'⟩
          exact ⟨i, k, by omega, by omega, hsem⟩
    · rintro ⟨i, j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j k with hjk | hjk
      · exact Or.inl ⟨i, j, h1, hjk, h3⟩
      · have hjk : j = k := by omega
        subst hjk
        right
        rcases Nat.lt_or_ge i j with hij | hij
        · obtain ⟨d, hd', hsem⟩ := (hd j (Nat.le_refl _)).mp ⟨i, hij, h3⟩
          refine ⟨d, List.mem_cons_of_mem _ hd', ?_⟩
          have := (nullable_iff hs d (hp d hd') j).mp hsem
          rw [hnk] at this; exact this
        · have : i = j := by omega
          subst this
          refine ⟨r, List.mem_cons_self .., ?_⟩
          have := (nullable_iff hs r hr i).mp h3
          rw [hnk] at this; exact this
  · intro d hd'
    simp only [mstep, mem_canon, List.mem_flatMap] at hd'
    obtain ⟨d0, hd0, hd'⟩ := hd'
    exact prod_pder _ _ d0 (hall d0 hd0) d hd'
  · intro j hj
    simp only [mstep, mem_canon, List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hsem⟩
      have hd0 : ∃ d ∈ r :: m.ds, Sem s d k j := by
        rcases Nat.lt_or_ge i k with hik | hik
        · obtain ⟨d, hd', h'⟩ := (hd j (by omega)).mp ⟨i, hik, hsem⟩
          exact ⟨d, List.mem_cons_of_mem _ hd', h'⟩
        · have : i = k := by omega
          subst this
          exact ⟨r, List.mem_cons_self .., hsem⟩
      obtain ⟨d, hd', h'⟩ := hd0
      obtain ⟨d', hd'', h''⟩ := (pder_iff hs hk d (hall d hd') j).mp ⟨h', by omega⟩
      exact ⟨d', ⟨d, hd', hd''⟩, h''⟩
    · rintro ⟨d', ⟨d, hd', hd''⟩, h''⟩
      have := (pder_iff hs hk d (hall d hd') j).mpr ⟨d', hd'', h''⟩
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact ⟨k, by omega, this.1⟩
      · obtain ⟨i, hi, hsem⟩ := (hd j (by omega)).mpr ⟨d, hd', this.1⟩
        exact ⟨i, by omega, hsem⟩

theorem minv_final {s : Array Char} (hs : DigSp s) {r : Regex} (hr : Prod r = true) {m : MS}
    (h : MInv s r s.size m) :
    mfinal r m (s.size == 0) = true ↔ ∃ i j, i ≤ s.size ∧ Sem s r i j := by
  obtain ⟨hf, hp, hd⟩ := h
  simp only [mfinal, Bool.or_eq_true, List.any_eq_true]
  rw [hf]
  constructor
  · rintro (⟨i, j, h1, h2, h3⟩ | ⟨d, hd', hn⟩)
    · exact ⟨i, j, by omega, h3⟩
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · have := (nullable_iff hs d hr s.size).mpr (by simpa using hn)
        exact ⟨s.size, s.size, Nat.le_refl _, this⟩
      · have := (nullable_iff hs d (hp d hd') s.size).mpr (by simpa using hn)
        obtain ⟨i, hi, hsem⟩ := (hd s.size (Nat.le_refl _)).mpr ⟨d, hd', this⟩
        exact ⟨i, s.size, by omega, hsem⟩
  · rintro ⟨i, j, hi, hsem⟩
    have hij := sem_le hsem
    have hjs : j ≤ s.size := by rcases sem_bound r i j hsem with h | h <;> omega
    rcases Nat.lt_or_ge j s.size with hj | hj
    · exact Or.inl ⟨i, j, hij, hj, hsem⟩
    · have : j = s.size := by omega
      subst this
      right
      rcases Nat.lt_or_ge i s.size with hi' | hi'
      · obtain ⟨d, hd', h'⟩ := (hd s.size (Nat.le_refl _)).mp ⟨i, hi', hsem⟩
        exact ⟨d, List.mem_cons_of_mem _ hd', by simpa using (nullable_iff hs d (hp d hd') _).mp h'⟩
      · have : i = s.size := by omega
        subst this
        exact ⟨r, List.mem_cons_self .., by simpa using (nullable_iff hs r hr _).mp hsem⟩

/-- Reading characters from position `k` on. -/
def mrun (r : Regex) : MS → List Char → Bool → MS
  | m, [], _ => m
  | m, c :: cs, first => mrun r (mstep r m c first) cs false

theorem minv_run {s : Array Char} (hs : DigSp s) {r : Regex} (hr : Prod r = true) :
    ∀ (rest : List Char) (k : Nat) (m : MS), MInv s r k m → (hk : k + rest.length = s.size) →
      (∀ n (h : n < rest.length), rest[n] = s[k + n]'(by omega)) →
      MInv s r s.size (mrun r m rest (k == 0))
  | [], k, m, h, hk, _ => by simp at hk; subst hk; exact h
  | c :: cs, k, m, h, hk, hc => by
    simp only [mrun]
    have hk' : k < s.size := by simp at hk; omega
    have hc0 : c = s[k] := by have := hc 0 (by simp); simpa using this
    have := minv_run hs hr cs (k + 1) _ (hc0 ▸ minv_step hs hr hk' h) (by simp at hk; omega)
      (fun n hn => by have := hc (n + 1) (by simp; omega); simp at this; rw [this]; congr 1; omega)
    simpa using this

theorem find_iff_sem {r : Regex} (hr : Simple r = true) (str : String) :
    r.find str = true ↔ ∃ i j, i ≤ str.toList.toArray.size ∧ Sem str.toList.toArray r i j := by
  simp only [Regex.find, List.any_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨i, hi, hne⟩
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨i, j, by omega, (ends_iff r hr i j).mp hj⟩
  · rintro ⟨i, j, hi, hsem⟩
    exact ⟨i, by omega, List.ne_nil_of_mem ((ends_iff r hr i j).mpr hsem)⟩

/-- **Matching by derivatives** decides `Regex.find` on strings of digits and spaces. -/
theorem find_eq_mrun {r : Regex} (hr : Simple r = true) (str : String)
    (hs : ∀ c ∈ str.toList, c ∈ pathChars) :
    r.find str = mfinal r (mrun r ⟨false, []⟩ str.toList true) (str.toList.length == 0) := by
  have hs' : DigSp str.toList.toArray := by
    intro k hk; simp only [List.getElem_toArray]; exact hs _ (List.getElem_mem _)
  have hp := prod_of_simple r hr
  have hinv := minv_run hs' hp str.toList 0 ⟨false, []⟩ (minv_zero _ r) (by simp) (by intro n h; simp)
  simp only [BEq.rfl] at hinv
  have := minv_final hs' hp hinv
  simp only [List.size_toArray] at this
  rw [Bool.eq_iff_iff, this, find_iff_sem hr]
  simp

end Company.Regions.K4.Trial
