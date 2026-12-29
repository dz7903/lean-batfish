import experiments.fattree.runs.trial.RegexSem

/-!
# Partial derivatives of regexes, and matching as a stream

For strings over digits and spaces (`SafeArr`), `Match` is computed left to right by
partial derivatives (`deriv`, `nullable`). `find_stream` reduces `Regex.find` to a fold over
the characters (`runT`).
-/

namespace FT

open LeanBatfish

def alpha : List Char := [' ', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

def SafeArr (s : Array Char) : Prop := ∀ k (h : k < s.size), s[k] ∈ alpha

theorem alpha_cases {c : Char} (h : c ∈ alpha) :
    c = ' ' ∨ c = '0' ∨ c = '1' ∨ c = '2' ∨ c = '3' ∨ c = '4' ∨ c = '5' ∨ c = '6' ∨ c = '7' ∨
      c = '8' ∨ c = '9' := by
  simpa [alpha] using h

theorem finish_iff (s : Array Char) (hs : SafeArr s) (i j : Nat) :
    j ∈ Regex.ends s .finish i ↔ (j = i ∧ i = s.size) := by
  simp only [Regex.ends]
  split
  · rename_i h; simp at h; subst h; simp
  · rename_i h0
    simp at h0
    split
    · rename_i h1
      have hc := alpha_cases (hs i (by omega))
      split
      · rename_i h2
        exfalso
        simp only [Bool.and_eq_true] at h2
        have h2 := h2.1
        rcases hc with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc <;> rw [hc] at h2 <;> exact absurd h2 (by decide)
      · simp; omega
    · split
      · split
        · rename_i h1 h2 h3
          exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at h3
          have hc := alpha_cases (hs i (by omega))
          rw [h3.1] at hc
          exact absurd hc (by decide)
        · simp; omega
      · simp; omega

/-! ## Monotonicity -/

theorem match_bound {s : Array Char} {r : Regex} (hs : simpleB r = true) {i j : Nat}
    (hi : i ≤ s.size) (h : Match s r i j) : i ≤ j ∧ j ≤ s.size :=
  ends_bound s r i j hi ((ends_iff s r hs i j hi).mpr h)

theorem repN_bound {s : Array Char} {a : Regex} (hs : simpleB a = true) :
    ∀ n i j, i ≤ s.size → RepN (Match s a) n i j → i ≤ j ∧ j ≤ s.size := by
  intro n
  induction n with
  | zero => intro i j hi h; simp [RepN] at h; omega
  | succ n ih =>
    intro i j hi h
    obtain ⟨k, hk, h⟩ := h
    have := match_bound hs hi hk
    have := ih k j this.2 h
    omega

/-! ## Non-nullable regexes -/

def nnB : Regex → Bool
  | .chars _ => true
  | .seq a b => nnB a || nnB b
  | .alt a b => nnB a && nnB b
  | .rep a mn _ => 1 ≤ mn && nnB a
  | _ => false

theorem nn_sound (s : Array Char) : ∀ r : Regex, nnB r = true → simpleB r = true → ∀ i j,
    i ≤ s.size → Match s r i j → i < j := by
  intro r
  induction r with
  | chars c =>
    intro _ _ i j _ h
    simp only [Match, Regex.ends] at h
    split at h
    · split at h <;> simp at h; omega
    · simp at h
  | seq a b iha ihb =>
    intro hn hs i j hi h
    simp only [nnB, Bool.or_eq_true, simpleB, Bool.and_eq_true] at hn hs
    obtain ⟨k, hk, h⟩ := h
    have hk' := match_bound hs.1 hi hk
    have hj' := match_bound hs.2 hk'.2 h
    rcases hn with hn | hn
    · have := iha hn hs.1 i k hi hk; omega
    · have := ihb hn hs.2 k j hk'.2 h; omega
  | alt a b iha ihb =>
    intro hn hs i j hi h
    simp only [nnB, Bool.and_eq_true, simpleB] at hn hs
    rcases h with h | h
    · exact iha hn.1 hs.1 i j hi h
    · exact ihb hn.2 hs.2 i j hi h
  | rep a mn mx iha =>
    intro hn hs i j hi h
    simp only [nnB, Bool.and_eq_true, decide_eq_true_eq, simpleB] at hn hs
    obtain ⟨n, hn1, _, h⟩ := h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨k, hk, h⟩ := h
      have := iha hn.2 hs.1 i k hi hk
      have := repN_bound hs.1 n k j (match_bound hs.1 hi hk).2 h
      omega
  | empty => intro hn; simp [nnB] at hn
  | start => intro hn; simp [nnB] at hn
  | finish => intro hn; simp [nnB] at hn

/-! ## Derivatives -/

/-- Unbounded repetitions repeat a non-nullable regex. -/
def okB : Regex → Bool
  | .seq a b => okB a && okB b
  | .alt a b => okB a && okB b
  | .rep a mn mx => okB a && (match mx with
      | none => nnB a
      | some m => mn == 0 && m == 1)
  | _ => true

theorem okB_simple : ∀ r : Regex, okB r = true → simpleB r = true := by
  intro r
  induction r with
  | seq a b iha ihb =>
    intro h; simp only [okB, Bool.and_eq_true, simpleB] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | alt a b iha ihb =>
    intro h; simp only [okB, Bool.and_eq_true, simpleB] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | rep a mn mx iha =>
    intro h
    simp only [okB, Bool.and_eq_true, simpleB] at h ⊢
    refine ⟨iha h.1, ?_⟩
    cases mx with
    | none => simp
    | some m => simp at h ⊢; omega
  | _ => intro _; rfl

def nullable : Regex → Bool → Option Char → Bool
  | .empty, _, _ => true
  | .chars _, _, _ => false
  | .seq a b, st, nx => nullable a st nx && nullable b st nx
  | .alt a b, st, nx => nullable a st nx || nullable b st nx
  | .rep a mn _, st, nx => mn == 0 || nullable a st nx
  | .start, st, _ => st
  | .finish, _, nx => nx.isNone

def mkSeq : Regex → Regex → Regex
  | .empty, b => b
  | a, b => .seq a b

def deriv : Regex → Bool → Char → List Regex
  | .empty, _, _ => []
  | .chars cc, _, c => if cc.contains c then [.empty] else []
  | .seq a b, st, c => (deriv a st c).map (mkSeq · b) ++
      (if nullable a st (some c) then deriv b st c else [])
  | .alt a b, st, c => deriv a st c ++ deriv b st c
  | .rep a mn mx, st, c => match mx with
      | none => (deriv a st c).map (mkSeq · (.rep a (mn - 1) none))
      | some _ => deriv a st c
  | .start, _, _ => []
  | .finish, _, _ => []

theorem match_mkSeq (s : Array Char) (a b : Regex) (i j : Nat) :
    Match s (mkSeq a b) i j ↔ Match s (.seq a b) i j := by
  cases a <;> simp [mkSeq, Match]

theorem okB_mkSeq {a b : Regex} (ha : okB a = true) (hb : okB b = true) : okB (mkSeq a b) = true := by
  cases a <;> simp_all [mkSeq, okB]

theorem nullable_iff (s : Array Char) (hs : SafeArr s) : ∀ r : Regex, simpleB r = true → ∀ i,
    i ≤ s.size → (Match s r i i ↔ nullable r (i == 0) s[i]? = true) := by
  intro r
  induction r with
  | empty => intro _ i _; simp [Match, nullable]
  | chars c =>
    intro _ i _
    simp only [Match, Regex.ends, nullable]
    split
    · split <;> simp
    · simp
  | start =>
    intro _ i _
    simp only [Match, Regex.ends, nullable]
    split <;> simp_all
  | finish =>
    intro _ i hi
    simp only [Match, nullable, finish_iff s hs]
    simp only [true_and, Option.isNone_iff_eq_none]
    constructor
    · intro h; subst h; simp
    · intro h; simp at h; omega
  | seq a b iha ihb =>
    intro hsr i hi
    simp only [simpleB, Bool.and_eq_true] at hsr
    simp only [Match, nullable, Bool.and_eq_true]
    constructor
    · rintro ⟨k, hk, h⟩
      have h1 := match_bound hsr.1 hi hk
      have h2 := match_bound hsr.2 h1.2 h
      have : k = i := by omega
      subst this
      exact ⟨(iha hsr.1 k hi).mp hk, (ihb hsr.2 k hi).mp h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨i, (iha hsr.1 i hi).mpr h1, (ihb hsr.2 i hi).mpr h2⟩
  | alt a b iha ihb =>
    intro hsr i hi
    simp only [simpleB, Bool.and_eq_true] at hsr
    simp only [Match, nullable, Bool.or_eq_true, iha hsr.1 i hi, ihb hsr.2 i hi]
  | rep a mn mx iha =>
    intro hsr i hi
    simp only [simpleB, Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none,
      beq_iff_eq] at hsr
    simp only [Match, nullable, Bool.or_eq_true, beq_iff_eq]
    have hrep : ∀ n, RepN (Match s a) n i i ↔ (n = 0 ∨ Match s a i i) := by
      intro n
      cases n with
      | zero => simp [RepN]
      | succ n =>
        simp only [RepN, Nat.add_one_ne_zero, false_or]
        constructor
        · rintro ⟨k, hk, h⟩
          have h1 := match_bound hsr.1 hi hk
          have h2 := repN_bound hsr.1 n k i h1.2 h
          have : k = i := by omega
          subst this; exact hk
        · intro h
          refine ⟨i, h, ?_⟩
          clear iha
          induction n with
          | zero => rfl
          | succ n ih => exact ⟨i, h, ih⟩
    rw [← iha hsr.1 i hi]
    constructor
    · rintro ⟨n, hn1, _, h⟩
      rcases (hrep n).mp h with h | h
      · left; omega
      · right; exact h
    · rintro (h | h)
      · subst h; exact ⟨0, Nat.le_refl _, by intro m _; omega, rfl⟩
      · rcases hsr.2 with hmx | ⟨hmn, hmx⟩
        · subst hmx; exact ⟨mn, Nat.le_refl _, by simp, (hrep mn).mpr (Or.inr h)⟩
        · subst hmn; exact ⟨0, Nat.le_refl _, by intro m _; omega, rfl⟩

theorem deriv_ok : ∀ (r : Regex) (st : Bool) (c : Char), okB r = true → ∀ ρ ∈ deriv r st c, okB ρ = true := by
  intro r
  induction r with
  | empty => intro st c _ ρ h; simp [deriv] at h
  | chars cc =>
    intro st c _ ρ h
    simp only [deriv] at h
    split at h <;> simp at h; subst h; rfl
  | seq a b iha ihb =>
    intro st c hr ρ h
    simp only [okB, Bool.and_eq_true] at hr
    simp only [deriv, List.mem_append, List.mem_map] at h
    rcases h with ⟨ρ', h', rfl⟩ | h
    · exact okB_mkSeq (iha st c hr.1 ρ' h') hr.2
    · split at h
      · exact ihb st c hr.2 ρ h
      · simp at h
  | alt a b iha ihb =>
    intro st c hr ρ h
    simp only [okB, Bool.and_eq_true] at hr
    simp only [deriv, List.mem_append] at h
    rcases h with h | h
    · exact iha st c hr.1 ρ h
    · exact ihb st c hr.2 ρ h
  | rep a mn mx iha =>
    intro st c hr ρ h
    simp only [okB, Bool.and_eq_true] at hr
    cases mx with
    | none =>
      simp only [deriv, List.mem_map] at h
      obtain ⟨ρ', h', rfl⟩ := h
      refine okB_mkSeq (iha st c hr.1 ρ' h') ?_
      simp only [okB, Bool.and_eq_true]
      exact ⟨hr.1, hr.2⟩
    | some m =>
      simp only [deriv] at h
      exact iha st c hr.1 ρ h
  | start => intro st c _ ρ h; simp [deriv] at h
  | finish => intro st c _ ρ h; simp [deriv] at h

theorem deriv_iff (s : Array Char) (hs : SafeArr s) : ∀ r : Regex, okB r = true → ∀ i j
    (hi : i < s.size), (Match s r i j ∧ i < j ↔ ∃ ρ ∈ deriv r (i == 0) s[i], Match s ρ (i+1) j) := by
  intro r
  induction r with
  | empty => intro _ i j hi; simp [Match, deriv]; omega
  | chars cc =>
    intro _ i j hi
    simp only [Match, Regex.ends, deriv, hi, dite_true]
    split <;> simp [Match] <;> omega
  | start =>
    intro _ i j hi
    simp only [Match, Regex.ends, deriv]
    split <;> simp <;> omega
  | finish =>
    intro _ i j hi
    simp only [Match, finish_iff s hs, deriv]
    simp; omega
  | seq a b iha ihb =>
    intro hr i j hi
    have hr' := hr
    simp only [okB, Bool.and_eq_true] at hr
    have hsa := okB_simple a hr.1
    have hsb := okB_simple b hr.2
    have hnull := nullable_iff s hs a hsa i (by omega)
    rw [show s[i]? = some s[i] by simp [hi]] at hnull
    simp only [Match, deriv, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨⟨k, hk, h⟩, hij⟩
      by_cases hki : k = i
      · subst hki
        have hn := hnull.mp hk
        obtain ⟨ρ, hρ, hm⟩ := (ihb hr.2 k j hi).mp ⟨h, hij⟩
        exact ⟨ρ, Or.inr (by simp [hn, hρ]), hm⟩
      · have hb1 := match_bound hsa (by omega) hk
        obtain ⟨ρ, hρ, hm⟩ := (iha hr.1 i k hi).mp ⟨hk, by omega⟩
        exact ⟨mkSeq ρ b, Or.inl ⟨ρ, hρ, rfl⟩, (match_mkSeq s ρ b _ j).mpr ⟨k, hm, h⟩⟩
    · rintro ⟨ρ, hρ | hρ, hm⟩
      · obtain ⟨ρ', hρ', rfl⟩ := hρ
        obtain ⟨k, hk, h⟩ := (match_mkSeq s ρ' b _ j).mp hm
        have ⟨hk1, hk2⟩ := (iha hr.1 i k hi).mpr ⟨ρ', hρ', hk⟩
        have := match_bound hsb (match_bound hsa (by omega) hk1).2 h
        exact ⟨⟨k, hk1, h⟩, by omega⟩
      · split at hρ
        · rename_i hn
          have ⟨h1, h2⟩ := (ihb hr.2 i j hi).mpr ⟨ρ, hρ, hm⟩
          exact ⟨⟨i, hnull.mpr hn, h1⟩, h2⟩
        · simp at hρ
  | alt a b iha ihb =>
    intro hr i j hi
    simp only [okB, Bool.and_eq_true] at hr
    simp only [Match, deriv, List.mem_append]
    rw [or_and_right, iha hr.1 i j hi, ihb hr.2 i j hi]
    constructor
    · rintro (⟨ρ, h1, h2⟩ | ⟨ρ, h1, h2⟩)
      · exact ⟨ρ, Or.inl h1, h2⟩
      · exact ⟨ρ, Or.inr h1, h2⟩
    · rintro ⟨ρ, h1 | h1, h2⟩
      · exact Or.inl ⟨ρ, h1, h2⟩
      · exact Or.inr ⟨ρ, h1, h2⟩
  | rep a mn mx iha =>
    intro hr i j hi
    simp only [okB, Bool.and_eq_true] at hr
    have hsa := okB_simple a hr.1
    cases mx with
    | none =>
      simp only [Match, deriv, List.mem_map]
      constructor
      · rintro ⟨⟨n, hn1, _, h⟩, hij⟩
        cases n with
        | zero => simp [RepN] at h; omega
        | succ n =>
          obtain ⟨k, hk, h⟩ := h
          have hik := nn_sound s a hr.2 hsa i k (by omega) hk
          obtain ⟨ρ, hρ, hm⟩ := (iha hr.1 i k hi).mp ⟨hk, hik⟩
          refine ⟨mkSeq ρ (.rep a (mn - 1) none), ⟨ρ, hρ, rfl⟩, ?_⟩
          rw [match_mkSeq]
          exact ⟨k, hm, n, by omega, by simp, h⟩
      · rintro ⟨_, ⟨ρ, hρ, rfl⟩, hm⟩
        rw [match_mkSeq] at hm
        obtain ⟨k, hk, n, hn1, _, h⟩ := hm
        have ⟨hk1, hk2⟩ := (iha hr.1 i k hi).mpr ⟨ρ, hρ, hk⟩
        have := repN_bound hsa n k j (match_bound hsa (by omega) hk1).2 h
        exact ⟨⟨n+1, by omega, by simp, k, hk1, h⟩, by omega⟩
    | some m =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨_, rfl, rfl⟩ := hr
      simp only [Match, deriv]
      rw [← iha (by simp_all) i j hi]
      constructor
      · rintro ⟨⟨n, _, hn1, h⟩, hij⟩
        have hn1 := hn1 1 rfl
        cases n with
        | zero => simp [RepN] at h; omega
        | succ n =>
          cases n with
          | zero =>
            obtain ⟨k, hk, hkj⟩ := h
            simp only [RepN] at hkj; subst hkj
            exact ⟨hk, hij⟩
          | succ n => omega
      · rintro ⟨h, hij⟩
        exact ⟨⟨1, by omega, by simp, j, h, rfl⟩, hij⟩

end FT
