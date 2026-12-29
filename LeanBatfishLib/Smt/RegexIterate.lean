import LeanBatfish
import LeanBatfishLib.Smt.Private

/-!
# What the matcher computes for a repetition

`Regex.ends` computes the ends of the matches of a repetition with a search (`Regex.iterate`): round by
round, dropping positions seen before, with fuel. `iterate_none` and `iterate_one` say what comes out, when every
step moves forward: the positions that a chain of enough steps reaches (`Chain`), for repetitions without
bound (`*`, `+`) and of at most once (`?`).

The proofs about the search were found by an agent of group B in the experiment on a company network
(branch `experiment-regions-as-paths`, trial `opus-B-regions-K4-ExternalRoute`), who had to build a semantics of
the matcher from scratch.
-/

namespace LeanBatfish.Smt.FindBridge

open LeanBatfish

theorem mem_insertSorted (y : Nat) : ∀ (xs : List Nat) (x : Nat),
    y ∈ (private% LeanBatfish.Regex.insertSorted) xs x ↔ y = x ∨ y ∈ xs
  | [], x => by
    show y ∈ [x] ↔ _
    simp
  | z :: zs, x => by
    show y ∈ (if x < z then x :: z :: zs else if x == z then z :: zs
      else z :: (private% LeanBatfish.Regex.insertSorted) zs x) ↔ _
    split
    · simp
    · split
      · rename_i h
        simp only [beq_iff_eq] at h
        subst h
        simp
      · rw [List.mem_cons, mem_insertSorted y zs x, List.mem_cons]
        simp only [or_left_comm]

theorem mem_union (y : Nat) : ∀ (ys xs : List Nat),
    y ∈ (private% LeanBatfish.Regex.union) xs ys ↔ y ∈ xs ∨ y ∈ ys
  | [], xs => by
    show y ∈ xs ↔ _
    simp
  | z :: zs, xs => by
    show y ∈ zs.foldl (private% LeanBatfish.Regex.insertSorted)
      ((private% LeanBatfish.Regex.insertSorted) xs z) ↔ _
    have := mem_union y zs ((private% LeanBatfish.Regex.insertSorted) xs z)
    simp only [show ∀ a b, (private% LeanBatfish.Regex.union) a b =
      b.foldl (private% LeanBatfish.Regex.insertSorted) a from fun _ _ => rfl] at this
    rw [this, mem_insertSorted, List.mem_cons]
    simp only [or_assoc, or_left_comm, or_comm]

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
    (private% LeanBatfish.Regex.iterate) step F m mx (fuel + 1) A =
      if F.isEmpty || mx == some 0 then A else
        (private% LeanBatfish.Regex.iterate) step
          (if m - 1 == 0 then (F.foldl (fun s p => (private% LeanBatfish.Regex.union) s (step p)) []).filter
              (fun p => !A.contains p)
            else F.foldl (fun s p => (private% LeanBatfish.Regex.union) s (step p)) [])
          (m - 1) (mx.map (· - 1)) fuel
          (if m - 1 == 0 then (private% LeanBatfish.Regex.union) A
              (F.foldl (fun s p => (private% LeanBatfish.Regex.union) s (step p)) []) else A) := by
  rfl

theorem iterate_eq_zero (F : List Nat) (m : Nat) (mx : Option Nat) (A : List Nat) :
    (private% LeanBatfish.Regex.iterate) step F m mx 0 A = A := by
  rfl

theorem mem_next (F : List Nat) (q : Nat) :
    q ∈ F.foldl (fun s p => (private% LeanBatfish.Regex.union) s (step p)) [] ↔ ∃ p ∈ F, q ∈ step p := by
  suffices ∀ acc, q ∈ F.foldl (fun s p => (private% LeanBatfish.Regex.union) s (step p)) acc ↔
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
    ∀ j, j ∈ (private% LeanBatfish.Regex.iterate) step F m none fuel A ↔ Clo step A j := by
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
    ∀ j, j ∈ (private% LeanBatfish.Regex.iterate) step F m none fuel [] ↔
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
    j ∈ (private% LeanBatfish.Regex.iterate) step [i] min none (B + min + 1) (if min == 0 then [i] else []) ↔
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
    j ∈ (private% LeanBatfish.Regex.iterate) step [i] min (some 1) (fuel + 1) (if min == 0 then [i] else []) ↔
      ∃ n, min ≤ n ∧ n ≤ 1 ∧ Chain (fun p q => q ∈ step p) n i j := by
  rw [iterate_eq_succ]
  simp only [List.isEmpty_cons, Bool.false_or, beq_iff_eq, Option.some.injEq, Nat.one_ne_zero,
    ↓reduceIte, Option.map_some, Nat.sub_self]
  have h0 : ∀ F A, (private% LeanBatfish.Regex.iterate) step F (min - 1) (some 0) fuel A = A := by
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


end LeanBatfish.Smt.FindBridge
