import experiments.fattree.runs.trial.RegexEq

/-!
# What the regex matcher computes

A relational semantics `M` of regexes on a string (an array of characters), and the proof that
the matcher `ends` (the copy of `LeanBatfish.Regex.ends`) computes it, for the regexes this
network uses (`Sup`): repetitions `*`, `+` and `?` of bodies that never match the empty string,
on strings without line terminators.
-/

namespace Company.Trial.Rx

open LeanBatfish

inductive M (s : Array Char) : Regex → Nat → Nat → Prop
  | empty (i : Nat) : M s .empty i i
  | chars (c : CharClass) (i : Nat) (h : i < s.size) (hc : c.contains s[i] = true) : M s (.chars c) i (i + 1)
  | seq (a b : Regex) (i k j : Nat) : M s a i k → M s b k j → M s (.seq a b) i j
  | altL (a b : Regex) (i j : Nat) : M s a i j → M s (.alt a b) i j
  | altR (a b : Regex) (i j : Nat) : M s b i j → M s (.alt a b) i j
  | repZero (a : Regex) (mx : Option Nat) (i : Nat) : M s (.rep a 0 mx) i i
  | repStep (a : Regex) (mn : Nat) (mx : Option Nat) (i k j : Nat) : mx ≠ some 0 → M s a i k →
      M s (.rep a (mn - 1) (mx.map (· - 1))) k j → M s (.rep a mn mx) i j
  | start : M s .start 0 0
  | finish : M s .finish s.size s.size

/-- Never matches the empty string. -/
def nn : Regex → Bool
  | .chars _ => true
  | .seq a b => nn a || nn b
  | .alt a b => nn a && nn b
  | .rep a mn _ => decide (1 ≤ mn) && nn a
  | _ => false

/-- The regexes whose matching is proved. -/
def Sup : Regex → Bool
  | .seq a b => Sup a && Sup b
  | .alt a b => Sup a && Sup b
  | .rep a mn mx => Sup a && nn a && ((mx == none && decide (mn ≤ 1)) || (mn == 0 && mx == some 1))
  | _ => true

def okChar (c : Char) : Bool := c == ' ' || ('0' ≤ c && c ≤ '9')

/-! ## Lists of positions -/

theorem mem_insertSorted : ∀ (xs : List Nat) (y x : Nat), x ∈ insertSorted xs y ↔ x ∈ xs ∨ x = y
  | [], y, x => by simp [insertSorted]
  | z :: zs, y, x => by
    simp only [insertSorted]
    split
    · simp only [List.mem_cons]; simp only [or_assoc, or_comm, or_left_comm]
    · split
      · rename_i h; simp at h; subst h; simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inl h
        · intro h; rcases h with h | h
          · exact h
          · exact Or.inl h
      · simp only [List.mem_cons, mem_insertSorted zs y x]; simp only [or_assoc, or_comm, or_left_comm]

theorem mem_union_foldl : ∀ (ys xs : List Nat) (x : Nat), x ∈ ys.foldl insertSorted xs ↔ x ∈ xs ∨ x ∈ ys
  | [], xs, x => by simp
  | y :: ys, xs, x => by
    simp only [List.foldl_cons, mem_union_foldl ys, mem_insertSorted, List.mem_cons]
    simp only [or_assoc, or_comm, or_left_comm]

theorem mem_union {xs ys : List Nat} {x : Nat} : x ∈ union xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  unfold union; exact mem_union_foldl ys xs x

theorem mem_foldl_union {g : Nat → List Nat} : ∀ (F acc : List Nat) (x : Nat),
    x ∈ F.foldl (fun s p => union s (g p)) acc ↔ x ∈ acc ∨ ∃ p ∈ F, x ∈ g p
  | [], acc, x => by simp
  | p :: F, acc, x => by
    simp only [List.foldl_cons, mem_foldl_union F, mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨q, hq, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl rfl, h⟩
      · exact Or.inr ⟨q, Or.inr hq, h⟩
    · rintro (h | ⟨q, rfl | hq, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨q, hq, h⟩

/-! ## Breadth-first search in `iterate` -/

/-- `j` is reached from `i` in one or more steps. -/
inductive RReach (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | one {i j : Nat} : R i j → RReach R i j
  | more {i k j : Nat} : R i k → RReach R k j → RReach R i j

abbrev Reach (step : Nat → List Nat) : Nat → Nat → Prop := RReach (fun a b => b ∈ step a)

theorem bfs (step : Nat → List Nat) (sz : Nat) (hstep : ∀ a b, a ≤ sz → b ∈ step a → a < b ∧ b ≤ sz) :
    ∀ fuel (F acc : List Nat) (k : Nat), (∀ f ∈ F, f ∈ acc) → (∀ a ∈ acc, a ∉ F → ∀ b ∈ step a, b ∈ acc) →
      (∀ f ∈ F, k ≤ f ∧ f ≤ sz) → sz < k + fuel →
      let R := iterate step F 0 none fuel acc
      (∀ x ∈ acc, x ∈ R) ∧ (∀ a ∈ R, ∀ b ∈ step a, b ∈ R) ∧
        (∀ x ∈ R, x ∈ acc ∨ ∃ f ∈ F, Reach step f x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro F acc k h1 h2 h3 h4
    simp only [iterate]
    refine ⟨fun x hx => hx, fun a ha b hb => ?_, fun x hx => Or.inl hx⟩
    by_cases haF : a ∈ F
    · have := h3 a haF; omega
    · exact h2 a ha haF b hb
  | succ fuel ih =>
    intro F acc k h1 h2 h3 h4
    simp only [iterate]
    by_cases hF : F.isEmpty = true
    · simp only [hF, Bool.true_or, ite_true]
      refine ⟨fun x hx => hx, fun a ha b hb => ?_, fun x hx => Or.inl hx⟩
      have : a ∉ F := by simp at hF; simp [hF]
      exact h2 a ha this b hb
    · simp only [hF, Bool.false_or, Bool.false_eq_true, ite_false, Nat.zero_sub, beq_self_eq_true,
        ite_true, Option.map_none]
      have hnext : ∀ x, x ∈ F.foldl (fun s p => union s (step p)) [] ↔ ∃ p ∈ F, x ∈ step p := by
        intro x; simp only [mem_foldl_union]; simp
      obtain ⟨r1, r2, r3⟩ := ih ((F.foldl (fun s p => union s (step p)) []).filter fun p => !acc.contains p)
        (union acc (F.foldl (fun s p => union s (step p)) [])) (k + 1)
        (by intro f hf; simp at hf; exact mem_union.mpr (Or.inr hf.1))
        (by
          intro a ha haF' b hb
          rcases mem_union.mp ha with ha | ha
          · by_cases haF : a ∈ F
            · exact mem_union.mpr (Or.inr ((hnext b).mpr ⟨a, haF, hb⟩))
            · exact mem_union.mpr (Or.inl (h2 a ha haF b hb))
          · have : a ∈ acc := by
              cases hc : acc.contains a
              · exfalso; apply haF'; simp only [List.mem_filter, ha, hc, true_and]; rfl
              · simpa using hc
            by_cases haF : a ∈ F
            · exact mem_union.mpr (Or.inr ((hnext b).mpr ⟨a, haF, hb⟩))
            · exact mem_union.mpr (Or.inl (h2 a this haF b hb)))
        (by
          intro f hf
          simp at hf
          obtain ⟨p, hp, hfp⟩ := (hnext f).mp hf.1
          have := hstep p f (h3 p hp).2 hfp
          have := h3 p hp
          omega)
        (by omega)
      refine ⟨fun x hx => r1 x (mem_union.mpr (Or.inl hx)), r2, fun x hx => ?_⟩
      rcases r3 x hx with h | ⟨f, hf, hr⟩
      · rcases mem_union.mp h with h | h
        · exact Or.inl h
        · obtain ⟨p, hp, hxp⟩ := (hnext x).mp h
          exact Or.inr ⟨p, hp, .one hxp⟩
      · simp at hf
        obtain ⟨p, hp, hfp⟩ := (hnext f).mp hf.1
        exact Or.inr ⟨p, hp, .more hfp hr⟩

/-! ## Properties of the semantics -/

theorem M_mono {s : Array Char} {r : Regex} {i j : Nat} (h : M s r i j) : i ≤ j := by
  induction h <;> omega

theorem M_le {s : Array Char} {r : Regex} {i j : Nat} (h : M s r i j) (hi : i ≤ s.size) : j ≤ s.size := by
  induction h with
  | empty => exact hi
  | chars _ _ h1 => omega
  | seq _ _ _ _ _ _ _ iha ihb => exact ihb (iha hi)
  | altL _ _ _ _ _ ih => exact ih hi
  | altR _ _ _ _ _ ih => exact ih hi
  | repZero => exact hi
  | repStep _ _ _ _ _ _ _ _ _ iha ihr => exact ihr (iha hi)
  | start => omega
  | finish => omega

theorem nn_lt {s : Array Char} {r : Regex} {i j : Nat} (h : M s r i j) (hn : nn r = true) : i < j := by
  induction h with
  | empty => simp [nn] at hn
  | chars => omega
  | seq a b i k j ha hb iha ihb =>
    simp only [nn, Bool.or_eq_true] at hn
    have := M_mono ha; have := M_mono hb
    rcases hn with hn | hn
    · have := iha hn; omega
    · have := ihb hn; omega
  | altL a b i j ha iha => simp only [nn, Bool.and_eq_true] at hn; exact iha hn.1
  | altR a b i j hb ihb => simp only [nn, Bool.and_eq_true] at hn; exact ihb hn.2
  | repZero => simp [nn] at hn
  | repStep a mn mx i k j _ ha hr iha _ =>
    simp only [nn, Bool.and_eq_true] at hn
    have := iha hn.2; have := M_mono hr; omega
  | start => simp [nn] at hn
  | finish => simp [nn] at hn

theorem M_rep0 {s : Array Char} {a : Regex} {i j : Nat} :
    M s (.rep a 0 none) i j ↔ j = i ∨ RReach (M s a) i j := by
  constructor
  · intro h
    generalize hr : Regex.rep a 0 none = r at h
    induction h with
    | repZero => cases hr; exact Or.inl rfl
    | repStep a' mn mx i k j _ ha hrest _ ih =>
      cases hr
      rcases ih (by simp) with h | h
      · subst h; exact Or.inr (.one ha)
      · exact Or.inr (.more ha h)
    | _ => cases hr
  · rintro (rfl | h)
    · exact .repZero a none _
    · induction h with
      | one h => exact .repStep a 0 none _ _ _ (by simp) h (.repZero a none _)
      | more h _ ih => exact .repStep a 0 none _ _ _ (by simp) h ih

theorem M_rep1 {s : Array Char} {a : Regex} {i j : Nat} :
    M s (.rep a 1 none) i j ↔ RReach (M s a) i j := by
  constructor
  · intro h
    cases h with
    | repStep _ _ _ _ k _ _ ha hr =>
      rcases (M_rep0.mp hr) with h | h
      · subst h; exact .one ha
      · exact .more ha h
  · intro h
    cases h with
    | one h => exact .repStep a 1 none _ _ _ (by simp) h (.repZero a none _)
    | more h h' => exact .repStep a 1 none _ _ _ (by simp) h (M_rep0.mpr (Or.inr h'))

theorem M_rep01 {s : Array Char} {a : Regex} {i j : Nat} :
    M s (.rep a 0 (some 1)) i j ↔ j = i ∨ M s a i j := by
  constructor
  · intro h
    cases h with
    | repZero => exact Or.inl rfl
    | repStep _ _ _ _ k _ _ ha hr =>
      cases hr with
      | repZero => exact Or.inr ha
      | repStep _ _ _ _ _ _ hne _ _ => simp at hne
  · rintro (rfl | h)
    · exact .repZero a _ _
    · exact .repStep a 0 (some 1) _ _ _ (by simp) h (.repZero a _ _)

theorem reach_iff {step : Nat → List Nat} {R : Nat → Nat → Prop} {sz : Nat}
    (hR : ∀ p q, p ≤ sz → (q ∈ step p ↔ R p q)) (hle : ∀ p q, p ≤ sz → R p q → q ≤ sz) :
    ∀ {p q}, p ≤ sz → (Reach step p q ↔ RReach R p q) := by
  intro p q hp
  constructor
  · intro h
    induction h with
    | one h => exact .one ((hR _ _ hp).mp h)
    | more h _ ih => exact .more ((hR _ _ hp).mp h) (ih (hle _ _ hp ((hR _ _ hp).mp h)))
  · intro h
    induction h with
    | one h => exact .one ((hR _ _ hp).mpr h)
    | more h _ ih => exact .more ((hR _ _ hp).mpr h) (ih (hle _ _ hp h))

theorem closed_reach {step : Nat → List Nat} {R : List Nat} (hc : ∀ a ∈ R, ∀ b ∈ step a, b ∈ R)
    {i j : Nat} (hi : i ∈ R) (h : Reach step i j) : j ∈ R := by
  induction h with
  | one h => exact hc _ hi _ h
  | more h _ ih => exact ih (hc _ hi _ h)

def OkS (s : Array Char) : Prop := ∀ i (h : i < s.size), okChar s[i] = true

theorem not_lt_of_ok {c : Char} (h : okChar c = true) : isLineTerminator c = false ∧ (c == '\r') = false := by
  simp only [okChar, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv : c.toNat = 32 ∨ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rcases h with h | ⟨h1, h2⟩
    · subst h; decide
    · exact Or.inr ⟨h1, h2⟩
  have ne : ∀ d : Char, d.toNat ≠ 32 → d.toNat < 48 ∨ 57 < d.toNat → c ≠ d := by
    intro d h1 h2 hcd; subst hcd; omega
  simp only [isLineTerminator, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨ne _ (by decide) (by decide), ne _ (by decide) (by decide)⟩, ne _ (by decide) (by decide)⟩,
    ne _ (by decide) (by decide)⟩, ne _ (by decide) (by decide)⟩, ne _ (by decide) (by decide)⟩

/-! ## The matcher computes the semantics -/

theorem ends_iff {s : Array Char} (hs : OkS s) :
    ∀ (r : Regex), Sup r = true → ∀ i, i ≤ s.size → ∀ j, j ∈ ends s r i ↔ M s r i j := by
  intro r
  induction r with
  | empty =>
    intro _ i _ j; simp only [ends, List.mem_singleton]
    constructor
    · rintro rfl; exact .empty _
    · intro h; cases h; rfl
  | chars c =>
    intro _ i _ j; simp only [ends]
    constructor
    · intro h
      split at h
      · rename_i hi; split at h
        · rename_i hc; simp at h; subst h; exact .chars c i hi hc
        · simp at h
      · simp at h
    · intro h; cases h with
      | chars _ _ hi hc => simp [hi, hc]
  | seq a b iha ihb =>
    intro hsup i hi j
    simp only [Sup, Bool.and_eq_true] at hsup
    simp only [ends]
    rw [show (fun acc j => union acc (ends s b j)) = (fun acc p => union acc (ends s b p)) from rfl]
    rw [mem_foldl_union]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨k, hk, hj⟩
      have hka := (iha hsup.1 i hi k).mp hk
      exact .seq a b i k j hka ((ihb hsup.2 k (M_le hka hi) j).mp hj)
    · intro h; cases h with
      | seq _ _ _ k _ ha hb =>
        exact ⟨k, (iha hsup.1 i hi k).mpr ha, (ihb hsup.2 k (M_le ha hi) j).mpr hb⟩
  | alt a b iha ihb =>
    intro hsup i hi j
    simp only [Sup, Bool.and_eq_true] at hsup
    simp only [ends, mem_union, iha hsup.1 i hi j, ihb hsup.2 i hi j]
    constructor
    · rintro (h | h)
      · exact .altL a b i j h
      · exact .altR a b i j h
    · intro h; cases h with
      | altL _ _ _ _ h => exact Or.inl h
      | altR _ _ _ _ h => exact Or.inr h
  | start =>
    intro _ i _ j; simp only [ends]
    constructor
    · intro h; split at h
      · rename_i h0; simp at h0 h; subst h0; subst h; exact .start
      · simp at h
    · intro h; cases h; simp
  | finish =>
    intro _ i hi j
    simp only [ends]
    constructor
    · intro h
      split at h
      · rename_i h0; simp at h0 h; subst h0; subst h; exact .finish
      · split at h
        · rename_i _ h1
          have := not_lt_of_ok (hs i (by omega))
          simp [this.1] at h
        · split at h
          · rename_i _ _ h2
            have := not_lt_of_ok (hs i (by omega))
            simp [this.2] at h
          · simp at h
    · intro h; cases h; simp
  | rep a mn mx ih =>
    intro hsup i hi j
    simp only [Sup, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsup
    obtain ⟨⟨hsa, hna⟩, hmm⟩ := hsup
    have hstep : ∀ p q, p ≤ s.size → q ∈ ends s a p → p < q ∧ q ≤ s.size := by
      intro p q hp hq
      have := (ih hsa p hp q).mp hq
      exact ⟨nn_lt this hna, M_le this hp⟩
    have hR : ∀ p q, p ≤ s.size → (q ∈ ends s a p ↔ M s a p q) := fun p q hp => ih hsa p hp q
    have hle : ∀ p q, p ≤ s.size → M s a p q → q ≤ s.size := fun p q hp h => M_le h hp
    rcases hmm with ⟨rfl, hmn⟩ | ⟨rfl, rfl⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmn with rfl | rfl
      · -- `*`
        rw [M_rep0]
        simp only [ends, repStart]
        have := bfs (ends s a) s.size hstep (s.size + 0 + 1) [i] [i] i (by simp) (by simp)
          (by simp; omega) (by omega)
        simp only [beq_self_eq_true, ite_true] at this ⊢
        obtain ⟨r1, r2, r3⟩ := this
        constructor
        · intro hj
          rcases r3 j hj with h | ⟨f, hf, h⟩
          · simp at h; exact Or.inl h
          · simp at hf; subst hf; exact Or.inr ((reach_iff hR hle hi).mp h)
        · rintro (rfl | h)
          · exact r1 j (by simp)
          · exact closed_reach r2 (r1 i (by simp)) ((reach_iff hR hle hi).mpr h)
      · -- `+`
        rw [M_rep1]
        simp only [ends, repStart]
        rw [show s.size + 1 + 1 = (s.size + 1) + 1 from rfl, iterate]
        simp
        have hX : ∀ x, x ∈ union [] (union [] (ends s a i)) ↔ M s a i x := by
          intro x; simp only [mem_union, List.not_mem_nil, false_or]; exact hR i x hi
        have hF : ∀ x, x ∈ List.filter (fun p => true) (union [] (ends s a i)) ↔ M s a i x := by
          intro x; simp only [List.mem_filter, and_true, mem_union, List.not_mem_nil, false_or]; exact hR i x hi
        obtain ⟨r1, r2, r3⟩ := bfs (ends s a) s.size hstep (s.size + 1) _ _ (i + 1)
          (fun f hf => (hX f).mpr ((hF f).mp hf))
          (fun a' ha hn => absurd ((hF a').mpr ((hX a').mp ha)) hn)
          (fun f hf => by have h1 := (hF f).mp hf; have := nn_lt h1 hna; have := M_le h1 hi; omega)
          (by omega)
        constructor
        · intro hj
          rcases r3 j hj with h | ⟨f, hf, h⟩
          · exact .one ((hX j).mp h)
          · have hf' := (hF f).mp hf
            exact .more hf' ((reach_iff hR hle (M_le hf' hi)).mp h)
        · intro h
          cases h with
          | one h => exact r1 j ((hX j).mpr h)
          | more h h' =>
            rename_i k
            exact closed_reach r2 (r1 k ((hX k).mpr h)) ((reach_iff hR hle (M_le h hi)).mpr h')
    · -- `?`
      rw [M_rep01]
      simp only [ends, repStart]
      rw [show s.size + 0 + 1 = s.size + 1 from rfl, iterate]
      simp
      have h0 : ∀ F acc, iterate (ends s a) F 0 (some 0) s.size acc = acc := by
        intro F acc; cases s.size <;> simp [iterate]
      rw [h0]
      simp only [mem_union, List.mem_singleton, List.not_mem_nil, false_or]
      rw [hR i j hi]

end Company.Trial.Rx
