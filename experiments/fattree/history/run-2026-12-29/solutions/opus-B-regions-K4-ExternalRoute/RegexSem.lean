import experiments.fattree.runs.trial.QSort

/-!
# What `Regex.ends` computes

A relational semantics `Sem` of regexes (match from position `i` to position `j` of a string), and
`ends_iff`: for regexes whose repetitions are bounded by one or have bodies that cannot match the
empty string (`Simple`), `Regex.ends` computes exactly the end positions of `Sem`.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish

/-! ## The private helpers of the matcher -/

theorem mem_insertSorted (x y : Nat) : ∀ xs : List Nat,
    x ∈ (core_private% "Regex.insertSorted") xs y ↔ x ∈ xs ∨ x = y
  | [] => by unfold_core_private "Regex.insertSorted"; simp
  | z :: zs => by
    unfold_core_private "Regex.insertSorted"
    split
    · simp only [List.mem_cons]; exact ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩
    · split
      · rename_i h; simp at h; subst h; simp only [List.mem_cons]
        constructor <;> intro h <;> rcases h with h | h <;> simp_all
      · rw [List.mem_cons, List.mem_cons, mem_insertSorted x y zs]; simp only [or_assoc]

theorem mem_union (x : Nat) : ∀ (ys xs : List Nat),
    x ∈ (core_private% "Regex.union") xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  intro ys
  induction ys with
  | nil => intro xs; unfold_core_private "Regex.union"; simp
  | cons y ys ih =>
    intro xs
    have : (core_private% "Regex.union") xs (y :: ys) =
        (core_private% "Regex.union") ((core_private% "Regex.insertSorted") xs y) ys := by
      unfold_core_private "Regex.union"; rfl
    rw [this, ih, mem_insertSorted]
    simp only [List.mem_cons, or_assoc]

/-! ## The iteration of repetitions -/

/-- `n` steps of `R` lead from `i` to `j`. -/
def Chain (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, i, j => j = i
  | n + 1, i, j => ∃ k, R i k ∧ Chain R n k j

theorem chain_succ_right {R : Nat → Nat → Prop} : ∀ n i k j, Chain R n i k → R k j → Chain R (n + 1) i j
  | 0, i, k, j, h1, h2 => ⟨j, by simp only [Chain] at h1; subst h1; exact h2, rfl⟩
  | n + 1, i, k, j, ⟨m, h1, h2⟩, h3 => ⟨m, h1, chain_succ_right n m k j h2 h3⟩

section iterate
variable (step : Nat → List Nat) (B : Nat) (hstep : ∀ p q, q ∈ step p → p < q ∧ q ≤ B)


/-- The closure of `A` under `R`. -/
def Clo (step : Nat → List Nat) (A : List Nat) (j : Nat) : Prop := ∃ p ∈ A, ∃ n, Chain (fun p q => q ∈ step p) n p j

theorem iterate_eq_succ (F : List Nat) (m : Nat) (mx : Option Nat) (fuel : Nat) (A : List Nat) :
    (core_private% "Regex.iterate") step F m mx (fuel + 1) A =
      if F.isEmpty || mx == some 0 then A else
        (core_private% "Regex.iterate") step
          (if m - 1 == 0 then (F.foldl (fun s p => (core_private% "Regex.union") s (step p)) []).filter
              (fun p => !A.contains p)
            else F.foldl (fun s p => (core_private% "Regex.union") s (step p)) [])
          (m - 1) (mx.map (· - 1)) fuel
          (if m - 1 == 0 then (core_private% "Regex.union") A
              (F.foldl (fun s p => (core_private% "Regex.union") s (step p)) []) else A) := by
  simp_core_private "Regex.iterate"

theorem iterate_eq_zero (F : List Nat) (m : Nat) (mx : Option Nat) (A : List Nat) :
    (core_private% "Regex.iterate") step F m mx 0 A = A := by
  unfold_core_private "Regex.iterate"; rfl

theorem mem_next (F : List Nat) (q : Nat) :
    q ∈ F.foldl (fun s p => (core_private% "Regex.union") s (step p)) [] ↔ ∃ p ∈ F, q ∈ step p := by
  suffices ∀ acc, q ∈ F.foldl (fun s p => (core_private% "Regex.union") s (step p)) acc ↔
      q ∈ acc ∨ ∃ p ∈ F, q ∈ step p by simpa using this []
  induction F with
  | nil => simp
  | cons p F ih =>
    intro acc
    rw [List.foldl_cons, ih, mem_union]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem clo_closed {A : List Nat} (h : ∀ p ∈ A, ∀ q ∈ step p, q ∈ A) {j : Nat} (hj : Clo step A j) : j ∈ A := by
  obtain ⟨p, hp, n, hc⟩ := hj
  induction n generalizing p with
  | zero => simp only [Chain] at hc; subst hc; exact hp
  | succ n ih =>
    obtain ⟨k, hk, hc⟩ := hc
    exact ih k (h p hp k hk) hc

include hstep in
theorem phase2 : ∀ fuel (F A : List Nat) (m : Nat), m ≤ 1 → (∀ q ∈ F, B + 1 ≤ q + fuel) →
    (∀ q ∈ F, q ∈ A) → (∀ q ∈ A, q ∉ F → ∀ q' ∈ step q, q' ∈ A) →
    ∀ j, j ∈ (core_private% "Regex.iterate") step F m none fuel A ↔ Clo step A j := by
  intro fuel
  induction fuel with
  | zero =>
    intro F A m _ hF hFA hA j
    rw [iterate_eq_zero]
    constructor
    · intro hj; exact ⟨j, hj, 0, rfl⟩
    · intro hj
      refine clo_closed step (fun p hp q hq => ?_) hj
      by_cases hpF : p ∈ F
      · have := hF p hpF; have := hstep p q hq; omega
      · exact hA p hp hpF q hq
  | succ fuel ih =>
    intro F A m hm hF hFA hA j
    rw [iterate_eq_succ]
    by_cases hE : F.isEmpty = true
    · simp only [hE, Bool.true_or, ↓reduceIte]
      have hF0 : F = [] := List.isEmpty_iff.mp hE
      subst hF0
      constructor
      · intro hj; exact ⟨j, hj, 0, rfl⟩
      · intro hj; exact clo_closed step (fun p hp q hq => hA p hp (by simp) q hq) hj
    · have hm0 : (m - 1 == 0) = true := by simp; omega
      simp only [hE, Bool.false_or, reduceCtorEq, beq_iff_eq, Option.some.injEq, hm0, ↓reduceIte,
        Option.map_none, Bool.false_eq_true]
      rw [ih _ _ (m - 1) (by omega)]
      · constructor
        · rintro ⟨p, hp, n, hc⟩
          rcases (mem_union p _ _).mp hp with hp | hp
          · exact ⟨p, hp, n, hc⟩
          · obtain ⟨p0, hp0, hq⟩ := (mem_next step F p).mp hp
            exact ⟨p0, hFA p0 hp0, n + 1, p, hq, hc⟩
        · rintro ⟨p, hp, n, hc⟩
          exact ⟨p, (mem_union p _ _).mpr (Or.inl hp), n, hc⟩
      · intro q hq
        obtain ⟨p0, hp0, hq0⟩ := (mem_next step F q).mp (List.mem_filter.mp hq).1
        have := hstep p0 q hq0; have := hF p0 hp0; omega
      · intro q hq
        exact (mem_union q _ _).mpr (Or.inr (List.mem_filter.mp hq).1)
      · intro q hq hqF q' hq'
        refine (mem_union q' _ _).mpr ?_
        rcases (mem_union q _ _).mp hq with hq | hq
        · by_cases hqF' : q ∈ F
          · exact Or.inr ((mem_next step F q').mpr ⟨q, hqF', hq'⟩)
          · exact Or.inl (hA q hq hqF' q' hq')
        · have : q ∈ A := Classical.byContradiction fun hn =>
            hqF (List.mem_filter.mpr ⟨hq, by simp [hn]⟩)
          by_cases hqF' : q ∈ F
          · exact Or.inr ((mem_next step F q').mpr ⟨q, hqF', hq'⟩)
          · exact Or.inl (hA q this hqF' q' hq')

include hstep in
theorem phase1 : ∀ m fuel (F : List Nat), 1 ≤ m → B + m + 1 ≤ fuel →
    ∀ j, j ∈ (core_private% "Regex.iterate") step F m none fuel [] ↔
      ∃ p ∈ F, ∃ n, m ≤ n ∧ Chain (fun p q => q ∈ step p) n p j := by
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro fuel F _ hfuel j
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [iterate_eq_succ]
    by_cases hE : F.isEmpty = true
    · have hF0 : F = [] := List.isEmpty_iff.mp hE
      subst hF0
      simp
    · simp only [hE, Bool.false_or, reduceCtorEq, beq_iff_eq, Option.some.injEq, ↓reduceIte,
        Option.map_none, Bool.false_eq_true, Nat.add_sub_cancel]
      cases m with
      | zero =>
        simp only [↓reduceIte]
        rw [phase2 step B hstep f _ _ 0 (Nat.zero_le _)]
        · constructor
          · rintro ⟨p, hp, n, hc⟩
            rcases (mem_union p _ _).mp hp with hp | hp
            · simp at hp
            · obtain ⟨p0, hp0, hq⟩ := (mem_next step F p).mp hp
              exact ⟨p0, hp0, n + 1, by omega, p, hq, hc⟩
          · rintro ⟨p, hp, n, hn, hc⟩
            cases n with
            | zero => omega
            | succ n =>
              obtain ⟨k, hk, hc⟩ := hc
              exact ⟨k, (mem_union k _ _).mpr (Or.inr ((mem_next step F k).mpr ⟨p, hp, hk⟩)), n, hc⟩
        · intro q _; omega
        · intro q hq
          exact (mem_union q _ _).mpr (Or.inr (List.mem_filter.mp hq).1)
        · intro q hq hqF
          exfalso
          rcases (mem_union q _ _).mp hq with hq | hq
          · simp at hq
          · exact hqF (List.mem_filter.mpr ⟨hq, by simp⟩)
      | succ m =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte]
        rw [ih f _ (by omega) (by omega)]
        constructor
        · rintro ⟨p, hp, n, hn, hc⟩
          obtain ⟨p0, hp0, hq⟩ := (mem_next step F p).mp hp
          exact ⟨p0, hp0, n + 1, by omega, p, hq, hc⟩
        · rintro ⟨p, hp, n, hn, hc⟩
          cases n with
          | zero => omega
          | succ n =>
            obtain ⟨k, hk, hc⟩ := hc
            exact ⟨k, (mem_next step F k).mpr ⟨p, hp, hk⟩, n, by omega, hc⟩

include hstep in
theorem iterate_none (i min : Nat) (j : Nat) :
    j ∈ (core_private% "Regex.iterate") step [i] min none (B + min + 1) (if min == 0 then [i] else []) ↔
      ∃ n, min ≤ n ∧ Chain (fun p q => q ∈ step p) n i j := by
  cases min with
  | zero =>
    simp only [BEq.rfl, ↓reduceIte]
    rw [phase2 step B hstep _ _ _ 0 (Nat.zero_le _) (by intro q _; omega) (fun q h => h)
      (fun q hq h => absurd hq h)]
    simp [Clo]
  | succ m =>
    simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte]
    rw [phase1 step B hstep _ _ _ (by omega) (by omega)]
    simp

theorem iterate_one (i min fuel : Nat) (j : Nat) :
    j ∈ (core_private% "Regex.iterate") step [i] min (some 1) (fuel + 1) (if min == 0 then [i] else []) ↔
      ∃ n, min ≤ n ∧ n ≤ 1 ∧ Chain (fun p q => q ∈ step p) n i j := by
  rw [iterate_eq_succ]
  simp only [List.isEmpty_cons, Bool.false_or, beq_iff_eq, Option.some.injEq, Nat.one_ne_zero,
    ↓reduceIte, Option.map_some, Nat.sub_self]
  have h0 : ∀ F A, (core_private% "Regex.iterate") step F (min - 1) (some 0) fuel A = A := by
    intro F A
    cases fuel with
    | zero => exact iterate_eq_zero step _ _ _ _
    | succ f => rw [iterate_eq_succ]; simp
  rw [h0]
  cases min with
  | zero =>
    simp only [Nat.zero_sub, ↓reduceIte, BEq.rfl]
    rw [mem_union, mem_next]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, Nat.le_refl _, Nat.zero_le _, rfl⟩
      · exact ⟨1, Nat.zero_le _, Nat.le_refl _, j, h, rfl⟩
    · rintro ⟨n, _, hn, hc⟩
      cases n with
      | zero => exact Or.inl hc
      | succ n =>
        have : n = 0 := by omega
        subst this
        obtain ⟨k, hk, hc⟩ := hc
        simp only [Chain] at hc; subst hc; exact Or.inr hk
  | succ m =>
    cases m with
    | zero =>
      simp only [Nat.sub_self, ↓reduceIte, Nat.add_one_ne_zero, beq_iff_eq]
      rw [mem_union, mem_next]
      simp only [List.not_mem_nil, List.mem_singleton, exists_eq_left, false_or]
      constructor
      · intro h; exact ⟨1, Nat.le_refl _, Nat.le_refl _, j, h, rfl⟩
      · rintro ⟨n, hn, hn', hc⟩
        have : n = 1 := by omega
        subst this
        obtain ⟨k, hk, hc⟩ := hc
        simp only [Chain] at hc; subst hc; exact hk
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte, beq_iff_eq]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro n h1 h2; omega

end iterate

/-! ## The relational semantics -/

/-- `r` matches the characters of `s` from position `i` to position `j`. -/
def Sem (s : Array Char) : Regex → Nat → Nat → Prop
  | .empty, i, j => j = i
  | .chars c, i, j => ∃ h : i < s.size, c.contains s[i] = true ∧ j = i + 1
  | .seq a b, i, j => ∃ k, Sem s a i k ∧ Sem s b k j
  | .alt a b, i, j => Sem s a i j ∨ Sem s b i j
  | .rep a min max, i, j => ∃ n, min ≤ n ∧ (∀ m, max = some m → n ≤ m) ∧ Chain (Sem s a) n i j
  | .start, i, j => i = 0 ∧ j = i
  | .finish, i, j => j ∈ Regex.ends s .finish i

/-- A lower bound of the length of a match. -/
def minLen : Regex → Nat
  | .chars _ => 1
  | .seq a b => minLen a + minLen b
  | .alt a b => Nat.min (minLen a) (minLen b)
  | .rep a min _ => min * minLen a
  | _ => 0

/-- Repetitions are of bodies that consume a character, at most once or without bound. -/
def Simple : Regex → Bool
  | .seq a b => Simple a && Simple b
  | .alt a b => Simple a && Simple b
  | .rep a _ max => Simple a && decide (1 ≤ minLen a) && (max == none || max == some 1)
  | _ => true

theorem chain_congr {R R' : Nat → Nat → Prop} (h : ∀ p q, R p q ↔ R' p q) :
    ∀ n i j, Chain R n i j ↔ Chain R' n i j
  | 0, i, j => Iff.rfl
  | n + 1, i, j => by
    simp only [Chain]
    exact exists_congr fun k => and_congr (h i k) (chain_congr h n k j)

theorem chain_minLen {R : Nat → Nat → Prop} {d : Nat} (h : ∀ p q, R p q → p + d ≤ q) :
    ∀ n i j, Chain R n i j → i + n * d ≤ j
  | 0, i, j, hc => by simp only [Chain] at hc; subst hc; simp
  | n + 1, i, j, ⟨k, hk, hc⟩ => by
    have := h i k hk; have := chain_minLen h n k j hc
    rw [Nat.add_mul]; omega

theorem chain_bound {R : Nat → Nat → Prop} {B : Nat} (h : ∀ p q, R p q → q = p ∨ q ≤ B) :
    ∀ n i j, Chain R n i j → j = i ∨ j ≤ B
  | 0, i, j, hc => by simp only [Chain] at hc; exact Or.inl hc
  | n + 1, i, j, ⟨k, hk, hc⟩ => by
    rcases chain_bound h n k j hc with h1 | h1
    · exact h1 ▸ h i k hk
    · exact Or.inr h1

theorem finish_mem {s : Array Char} {i j : Nat} (h : j ∈ Regex.ends s .finish i) : j = i ∧ i ≤ s.size := by
  simp only [Regex.ends] at h
  split at h
  · rename_i hc; simp at hc h; omega
  · split at h
    · split at h <;> simp at h; omega
    · split at h
      · split at h <;> simp at h; omega
      · simp at h

theorem sem_minLen {s : Array Char} : ∀ (r : Regex) i j, Sem s r i j → i + minLen r ≤ j
  | .empty, i, j, h => by simp only [Sem] at h; simp [minLen, h]
  | .chars c, i, j, h => by obtain ⟨_, _, rfl⟩ := h; simp [minLen]
  | .seq a b, i, j, ⟨k, h1, h2⟩ => by
    have := sem_minLen a i k h1; have := sem_minLen b k j h2; simp only [minLen]; omega
  | .alt a b, i, j, h => by
    simp only [minLen]
    rcases h with h | h
    · have := sem_minLen a i j h; simp only [Nat.min_def]; split <;> omega
    · have := sem_minLen b i j h; simp only [Nat.min_def]; split <;> omega
  | .rep a min max, i, j, ⟨n, hn, _, hc⟩ => by
    have := chain_minLen (fun p q h => sem_minLen a p q h) n i j hc
    simp only [minLen]
    have : min * minLen a ≤ n * minLen a := Nat.mul_le_mul_right _ hn
    omega
  | .start, i, j, h => by obtain ⟨_, rfl⟩ := h; simp [minLen]
  | .finish, i, j, h => by have := (finish_mem h).1; subst this; simp [minLen]

theorem sem_bound {s : Array Char} : ∀ (r : Regex) i j, Sem s r i j → j = i ∨ j ≤ s.size
  | .empty, i, j, h => Or.inl h
  | .chars c, i, j, h => by obtain ⟨hi, _, rfl⟩ := h; exact Or.inr hi
  | .seq a b, i, j, ⟨k, h1, h2⟩ => by
    rcases sem_bound a i k h1 with h1 | h1
    · subst h1; exact sem_bound b _ j h2
    · rcases sem_bound b k j h2 with h2 | h2
      · subst h2; exact Or.inr h1
      · exact Or.inr h2
  | .alt a b, i, j, h => by
    rcases h with h | h
    · exact sem_bound a i j h
    · exact sem_bound b i j h
  | .rep a min max, i, j, ⟨n, _, _, hc⟩ => chain_bound (fun p q h => sem_bound a p q h) n i j hc
  | .start, i, j, h => Or.inl h.2
  | .finish, i, j, h => Or.inl (finish_mem h).1

theorem mem_seqFold {s : Array Char} (b : Regex) (L : List Nat) (j : Nat) :
    j ∈ L.foldl (fun acc k => (core_private% "Regex.union") acc (Regex.ends s b k)) [] ↔
      ∃ k ∈ L, j ∈ Regex.ends s b k :=
  mem_next (fun k => Regex.ends s b k) L j

/-- **`Regex.ends` computes `Sem`** for simple regexes. -/
theorem ends_iff {s : Array Char} : ∀ (r : Regex), Simple r = true → ∀ i j,
    j ∈ Regex.ends s r i ↔ Sem s r i j
  | .empty, _, i, j => by simp [Regex.ends, Sem]
  | .chars c, _, i, j => by
    simp only [Regex.ends, Sem]
    split
    · rename_i hi
      split <;> simp_all
    · rename_i hi; simp [hi]
  | .seq a b, h, i, j => by
    simp only [Simple, Bool.and_eq_true] at h
    simp only [Regex.ends, Sem]
    rw [mem_seqFold]
    constructor
    · rintro ⟨k, hk, hj⟩
      exact ⟨k, (ends_iff a h.1 i k).mp hk, (ends_iff b h.2 k j).mp hj⟩
    · rintro ⟨k, hk, hj⟩
      exact ⟨k, (ends_iff a h.1 i k).mpr hk, (ends_iff b h.2 k j).mpr hj⟩
  | .alt a b, h, i, j => by
    simp only [Simple, Bool.and_eq_true] at h
    simp only [Regex.ends, Sem]
    rw [mem_union, ends_iff a h.1, ends_iff b h.2]
  | .rep a min max, h, i, j => by
    simp only [Simple, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hmin⟩, hmax⟩ := h
    simp only [Regex.ends, Sem]
    have hstep : ∀ p q, q ∈ Regex.ends s a p → p < q ∧ q ≤ s.size := by
      intro p q hq
      have hq := (ends_iff a ha p q).mp hq
      have h1 := sem_minLen a p q hq
      rcases sem_bound a p q hq with h2 | h2 <;> omega
    rcases hmax with rfl | rfl
    · rw [iterate_none _ s.size hstep i min j]
      simp only [reduceCtorEq, false_implies, implies_true, true_and]
      exact exists_congr fun n => and_congr Iff.rfl (chain_congr (fun p q => ends_iff a ha p q) n i j)
    · rw [show s.size + min + 1 = (s.size + min) + 1 from rfl, iterate_one]
      simp only [Option.some.injEq, forall_eq']
      exact exists_congr fun n => by rw [chain_congr (fun p q => ends_iff a ha p q) n i j]
  | .start, _, i, j => by
    simp only [Regex.ends, Sem]
    split <;> simp_all
  | .finish, _, i, j => by simp only [Sem]

end Company.Regions.K4.Trial
