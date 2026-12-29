import experiments.fattree.runs.trial.Rx

/-!
# Matching by partial derivatives

On strings of digits and spaces, `Regex.find` is computed left to right by partial derivatives
(`runFind`): `find_eq_runFind`.
-/

namespace Company.Rx

open LeanBatfish

deriving instance DecidableEq for CharClass
deriving instance DecidableEq for Regex

def okChar (c : Char) : Bool := c == ' ' || ('0' ≤ c && c ≤ '9')

theorem ltHandle : ∃ lt : Char → Bool,
    (∀ s x, Regex.ends s .finish x =
      if (x == s.size) = true then [x]
      else if h : x + 1 = s.size then
        if (lt s[x] && !(s[x] == '\n' && decide (x > 0) && s[x - 1]! == '\x0d')) = true then [x] else []
      else if h : x + 2 = s.size then if (s[x] == '\x0d' && s[x + 1] == '\n') = true then [x] else [] else []) ∧
    (∀ c, lt c = (c == '\n' || c == '\r' || c == '\u0085' || c == ' ' || c == ' ')) :=
  ⟨_, fun s x => Regex.ends.eq_7 s x, fun _ => rfl⟩

theorem okChar_not_lt (c : Char) (h : okChar c = true) :
    (c == '\n' || c == '\r' || c == '\u0085' || c == ' ' || c == ' ') = false := by
  simp only [okChar, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨h1, h2⟩
  · decide
  · simp only [Char.le_def] at h1 h2
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> subst he <;> simp_all <;> contradiction

/-- On strings of digits and spaces, `$` matches only at the end. -/
theorem finish_iff (s : Array Char) (hs : ∀ k (h : k < s.size), okChar s[k] = true) (i j : Nat) :
    j ∈ Regex.ends s .finish i ↔ (j = i ∧ i = s.size) := by
  obtain ⟨lt, heq, hlt⟩ := ltHandle
  rw [heq]
  split
  · rename_i h; simp at h; simp [h]
  · rename_i hne
    have hne' : i ≠ s.size := by simpa using hne
    split
    · rename_i h1
      have hc := hs i (by omega)
      rw [hlt, okChar_not_lt _ hc]
      simp; omega
    · split
      · rename_i h2
        have hc := hs i (by omega)
        have : (s[i] == '\x0d') = false := by
          have := okChar_not_lt _ hc
          simp only [Bool.or_eq_false_iff] at this
          exact this.1.1.1.2
        simp [this]; omega
      · simp; omega

/-! ## Nullability and partial derivatives -/

/-- Every iteration has a body that consumes and at most one iteration or no bound. -/
def CB : Regex → Bool
  | .seq a b => CB a && CB b
  | .alt a b => CB a && CB b
  | .rep a _ max => CB a && consumes a && (max == none || max == some 0 || max == some 1)
  | _ => true

theorem CB_eq_WF (r : Regex) : CB r = WF r := by
  induction r with
  | seq a b iha ihb => simp [CB, WF, iha, ihb]
  | alt a b iha ihb => simp [CB, WF, iha, ihb]
  | rep a _ _ iha => simp [CB, WF, iha]
  | _ => rfl

def nul (st en : Bool) : Regex → Bool
  | .empty => true
  | .chars _ => false
  | .seq a b => nul st en a && nul st en b
  | .alt a b => nul st en a || nul st en b
  | .rep _ min _ => min == 0
  | .start => st
  | .finish => en

def pd (st : Bool) (c : Char) : Regex → List Regex
  | .empty => []
  | .chars cc => if cc.contains c then [.empty] else []
  | .seq a b => (pd st c a).map (fun a' => .seq a' b) ++ (if nul st false a then pd st c b else [])
  | .alt a b => pd st c a ++ pd st c b
  | .rep a min max => if max == some 0 then [] else (pd st c a).map (fun a' => .seq a' (.rep a (min - 1) (max.map (· - 1))))
  | .start => []
  | .finish => []

section
variable (s : Array Char) (hs : ∀ k (h : k < s.size), okChar s[k] = true)
include hs

theorem nul_iff : ∀ (r : Regex), CB r = true → ∀ k, k ≤ s.size →
    (Mt s r k k ↔ nul (k == 0) (k == s.size) r = true) := by
  intro r
  induction r with
  | empty => intro _ k _; simp only [nul, iff_true]; exact .empty k
  | chars c => intro _ k _; simp only [nul, Bool.false_eq_true, iff_false]; intro h; cases h
  | seq a b iha ihb =>
    intro hc k hk
    simp only [CB, Bool.and_eq_true] at hc
    simp only [nul, Bool.and_eq_true]
    constructor
    · intro h; cases h with
      | @seq _ _ _ m _ h1 h2 =>
        have := h1.mono; have := h2.mono
        have : m = k := by omega
        subst this
        exact ⟨(iha hc.1 _ hk).mp h1, (ihb hc.2 _ hk).mp h2⟩
    · rintro ⟨h1, h2⟩; exact .seq ((iha hc.1 _ hk).mpr h1) ((ihb hc.2 _ hk).mpr h2)
  | alt a b iha ihb =>
    intro hc k hk
    simp only [CB, Bool.and_eq_true] at hc
    simp only [nul, Bool.or_eq_true]
    constructor
    · intro h; cases h with
      | altL h => exact Or.inl ((iha hc.1 _ hk).mp h)
      | altR h => exact Or.inr ((ihb hc.2 _ hk).mp h)
    · rintro (h | h)
      · exact .altL ((iha hc.1 _ hk).mpr h)
      · exact .altR ((ihb hc.2 _ hk).mpr h)
  | rep a min max _ =>
    intro hc k hk
    simp only [CB, Bool.and_eq_true] at hc
    simp only [nul, beq_iff_eq]
    constructor
    · intro h; cases h with
      | repNil h => exact h
      | repCons _ h1 h2 => have := h1.consumes hc.1.2; have := h2.mono; omega
    · intro h; exact .repNil h
  | start =>
    intro _ k _; simp only [nul, beq_iff_eq]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .start
  | finish =>
    intro _ k _; simp only [nul, beq_iff_eq]
    constructor
    · intro h; cases h with
      | finish _ h => exact ((finish_iff s hs k k).mp h).2
    · intro h; exact .finish k ((finish_iff s hs k k).mpr ⟨rfl, h⟩)

omit hs in
theorem CB_pd : ∀ (r : Regex), CB r = true → ∀ st c, ∀ r' ∈ pd st c r, CB r' = true := by
  intro r
  induction r with
  | empty => intro _ st c r' h; simp [pd] at h
  | chars cc => intro _ st c r' h; simp only [pd] at h; split at h <;> simp_all [CB]
  | seq a b iha ihb =>
    intro hc st c r' h
    simp only [CB, Bool.and_eq_true] at hc
    simp only [pd, List.mem_append, List.mem_map] at h
    rcases h with ⟨a', ha', rfl⟩ | h
    · simp [CB, iha hc.1 st c a' ha', hc.2]
    · split at h
      · exact ihb hc.2 st c r' h
      · simp at h
  | alt a b iha ihb =>
    intro hc st c r' h
    simp only [CB, Bool.and_eq_true] at hc
    simp only [pd, List.mem_append] at h
    rcases h with h | h
    · exact iha hc.1 st c r' h
    · exact ihb hc.2 st c r' h
  | rep a min max iha =>
    intro hc st c r' h
    have hc' := hc
    simp only [CB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [pd] at h
    split at h
    · simp at h
    · rename_i hm
      simp only [List.mem_map] at h
      obtain ⟨a', ha', rfl⟩ := h
      simp only [CB, iha hc.1.1 st c a' ha', Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq]
      refine ⟨⟨hc.1.1, hc.1.2⟩, ?_⟩
      rcases hc.2 with (rfl | rfl) | rfl
      · simp
      · simp at hm
      · simp
  | start => intro _ st c r' h; simp [pd] at h
  | finish => intro _ st c r' h; simp [pd] at h

theorem pd_iff : ∀ (r : Regex), CB r = true → ∀ k (hk : k < s.size) j,
    (k < j ∧ Mt s r k j) ↔ ∃ r' ∈ pd (k == 0) s[k] r, Mt s r' (k + 1) j := by
  intro r
  induction r with
  | empty =>
    intro _ k hk j; simp only [pd, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨h1, h2⟩; cases h2; omega
  | chars cc =>
    intro _ k hk j
    simp only [pd]
    constructor
    · rintro ⟨_, h⟩; cases h with
      | chars _ _ hi hc => simp [hc]; exact .empty _
    · intro h
      split at h
      · simp at h; cases h; exact ⟨by omega, .chars cc k hk ‹_›⟩
      · simp at h
  | seq a b iha ihb =>
    intro hc k hk j
    simp only [CB, Bool.and_eq_true] at hc
    simp only [pd, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨hkj, h⟩
      cases h with
      | @seq _ _ _ m _ h1 h2 =>
        have := h1.mono
        by_cases hm : m = k
        · subst hm
          have hn := (nul_iff s hs a hc.1 m (by omega)).mp h1
          have hn' : nul (m == 0) false a = true := by
            have : (m == s.size) = false := by simp; omega
            rw [this] at hn; exact hn
          obtain ⟨r', hr', hm'⟩ := (ihb hc.2 m hk j).mp ⟨hkj, h2⟩
          exact ⟨r', Or.inr (by simp [hn', hr']), hm'⟩
        · obtain ⟨a', ha', hm'⟩ := (iha hc.1 k hk m).mp ⟨by omega, h1⟩
          exact ⟨_, Or.inl ⟨a', ha', rfl⟩, .seq hm' h2⟩
    · rintro ⟨r', (⟨a', ha', rfl⟩ | h), hm⟩
      · cases hm with
        | seq h1 h2 =>
          obtain ⟨hkm, h1'⟩ := (iha hc.1 k hk _).mpr ⟨a', ha', h1⟩
          have := h2.mono
          exact ⟨by omega, .seq h1' h2⟩
      · split at h
        · rename_i hn
          obtain ⟨hkj, h2⟩ := (ihb hc.2 k hk j).mpr ⟨r', h, hm⟩
          have hn' : nul (k == 0) (k == s.size) a = true := by
            have : (k == s.size) = false := by simp; omega
            rw [this]; exact hn
          exact ⟨hkj, .seq ((nul_iff s hs a hc.1 k (by omega)).mpr hn') h2⟩
        · simp at h
  | alt a b iha ihb =>
    intro hc k hk j
    simp only [CB, Bool.and_eq_true] at hc
    simp only [pd, List.mem_append]
    constructor
    · rintro ⟨hkj, h⟩
      cases h with
      | altL h =>
        obtain ⟨r', hr', hm⟩ := (iha hc.1 k hk j).mp ⟨hkj, h⟩
        exact ⟨r', Or.inl hr', hm⟩
      | altR h =>
        obtain ⟨r', hr', hm⟩ := (ihb hc.2 k hk j).mp ⟨hkj, h⟩
        exact ⟨r', Or.inr hr', hm⟩
    · rintro ⟨r', hr' | hr', hm⟩
      · obtain ⟨hkj, h⟩ := (iha hc.1 k hk j).mpr ⟨r', hr', hm⟩; exact ⟨hkj, .altL h⟩
      · obtain ⟨hkj, h⟩ := (ihb hc.2 k hk j).mpr ⟨r', hr', hm⟩; exact ⟨hkj, .altR h⟩
  | rep a min max iha =>
    intro hc k hk j
    simp only [CB, Bool.and_eq_true] at hc
    simp only [pd]
    constructor
    · rintro ⟨hkj, h⟩
      cases h with
      | repNil => omega
      | @repCons _ _ _ _ m _ hmx h1 h2 =>
        have hkm := h1.consumes hc.1.2
        obtain ⟨a', ha', hm'⟩ := (iha hc.1.1 k hk m).mp ⟨hkm, h1⟩
        have : (max == some 0) = false := by simpa using hmx
        simp only [this, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        exact ⟨_, ⟨a', ha', rfl⟩, .seq hm' h2⟩
    · rintro ⟨r', hr', hm⟩
      split at hr'
      · simp at hr'
      · rename_i hmx
        simp only [List.mem_map] at hr'
        obtain ⟨a', ha', rfl⟩ := hr'
        cases hm with
        | seq h1 h2 =>
          obtain ⟨hkm, h1'⟩ := (iha hc.1.1 k hk _).mpr ⟨a', ha', h1⟩
          have := h2.mono
          exact ⟨by omega, .repCons (by simpa using hmx) h1' h2⟩
  | start =>
    intro _ k hk j; simp only [pd, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨h1, h2⟩; cases h2; omega
  | finish =>
    intro _ k hk j; simp only [pd, List.not_mem_nil, false_and, exists_false, iff_false]
    rintro ⟨h1, h2⟩; cases h2; omega

end

/-! ## The automaton -/

def dedupR : List Regex → List Regex
  | [] => []
  | x :: xs => let r := dedupR xs; if r.contains x then r else x :: r

theorem mem_dedupR {l : List Regex} {x : Regex} : x ∈ dedupR l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupR]
  | cons y l ih =>
    simp only [dedupR]
    split
    · rename_i h
      have h' := List.contains_iff_mem.mp h
      rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ih.mp h'
        · exact h
    · rw [List.mem_cons, List.mem_cons, ih]

abbrev Q := Bool × List Regex

def stepQ (r : Regex) (st : Bool) (q : Q) (c : Char) : Q :=
  (q.1 || (r :: q.2).any (nul st false), dedupR ((r :: q.2).flatMap (pd st c)))

def finalQ (r : Regex) (st : Bool) (q : Q) : Bool := q.1 || (r :: q.2).any (nul st true)

def runQ (r : Regex) : Bool → Q → List Char → Bool
  | st, q, [] => finalQ r st q
  | st, q, c :: cs => runQ r false (stepQ r st q c) cs


section
variable (s : Array Char) (hs : ∀ k (h : k < s.size), okChar s[k] = true) (r : Regex) (hr : CB r = true)
include hs hr

/-- The invariant of the automaton after `k` characters. -/
structure Inv (k : Nat) (q : Q) : Prop where
  cb : ∀ ρ ∈ q.2, CB ρ = true
  live : ∀ j, k ≤ j → ((∃ i < k, Mt s r i j) ↔ ∃ ρ ∈ q.2, Mt s ρ k j)
  found : q.1 = true ↔ ∃ i j, i ≤ j ∧ j < k ∧ Mt s r i j

theorem inv_step (k : Nat) (hk : k < s.size) (q : Q) (h : Inv s r k q) :
    Inv s r (k + 1) (stepQ r (k == 0) q s[k]) := by
  have hcb : ∀ ρ ∈ r :: q.2, CB ρ = true := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hr
    · exact h.cb ρ hρ
  -- Matches of `r` that started before `k + 1` and go on past `k`.
  have hlive : ∀ j, k ≤ j → ((∃ i < k + 1, Mt s r i j) ↔ ∃ ρ ∈ r :: q.2, Mt s ρ k j) := by
    intro j hj
    constructor
    · rintro ⟨i, hi, hm⟩
      by_cases hik : i = k
      · subst hik; exact ⟨r, List.mem_cons_self .., hm⟩
      · obtain ⟨ρ, hρ, hm'⟩ := (h.live j hj).mp ⟨i, by omega, hm⟩
        exact ⟨ρ, List.mem_cons_of_mem _ hρ, hm'⟩
    · rintro ⟨ρ, hρ, hm⟩
      rcases List.mem_cons.mp hρ with rfl | hρ
      · exact ⟨k, by omega, hm⟩
      · obtain ⟨i, hi, hm'⟩ := (h.live j hj).mpr ⟨ρ, hρ, hm⟩
        exact ⟨i, by omega, hm'⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ρ' hρ'
    simp only [stepQ, mem_dedupR, List.mem_flatMap] at hρ'
    obtain ⟨ρ, hρ, hρ'⟩ := hρ'
    exact CB_pd ρ (hcb ρ hρ) _ _ ρ' hρ'
  · intro j hj
    simp only [stepQ, mem_dedupR, List.mem_flatMap]
    rw [hlive j (by omega)]
    constructor
    · rintro ⟨ρ, hρ, hm⟩
      obtain ⟨ρ', hρ', hm'⟩ := (pd_iff s hs ρ (hcb ρ hρ) k hk j).mp ⟨by omega, hm⟩
      exact ⟨ρ', ⟨ρ, hρ, hρ'⟩, hm'⟩
    · rintro ⟨ρ', ⟨ρ, hρ, hρ'⟩, hm'⟩
      exact ⟨ρ, hρ, ((pd_iff s hs ρ (hcb ρ hρ) k hk j).mpr ⟨ρ', hρ', hm'⟩).2⟩
  · simp only [stepQ, Bool.or_eq_true, List.any_eq_true]
    rw [h.found]
    have hnul : ∀ ρ ∈ r :: q.2, (Mt s ρ k k ↔ nul (k == 0) false ρ = true) := by
      intro ρ hρ
      have := nul_iff s hs ρ (hcb ρ hρ) k (by omega)
      have hne : (k == s.size) = false := by simp; omega
      rw [hne] at this; exact this
    constructor
    · rintro (⟨i, j, hij, hjk, hm⟩ | ⟨ρ, hρ, hn⟩)
      · exact ⟨i, j, hij, by omega, hm⟩
      · obtain ⟨i, hi, hm⟩ := (hlive k (Nat.le_refl _)).mpr ⟨ρ, hρ, (hnul ρ hρ).mpr hn⟩
        exact ⟨i, k, by omega, by omega, hm⟩
    · rintro ⟨i, j, hij, hjk, hm⟩
      by_cases hjk' : j = k
      · subst hjk'
        obtain ⟨ρ, hρ, hm'⟩ := (hlive j (Nat.le_refl _)).mp ⟨i, by omega, hm⟩
        exact Or.inr ⟨ρ, hρ, (hnul ρ hρ).mp hm'⟩
      · exact Or.inl ⟨i, j, hij, by omega, hm⟩

theorem inv_final (q : Q) (h : Inv s r s.size q) :
    finalQ r (s.size == 0) q = true ↔ ∃ i ≤ s.size, ∃ j, Mt s r i j := by
  have hcb : ∀ ρ ∈ r :: q.2, CB ρ = true := by
    intro ρ hρ
    rcases List.mem_cons.mp hρ with rfl | hρ
    · exact hr
    · exact h.cb ρ hρ
  have hnul : ∀ ρ ∈ r :: q.2, (Mt s ρ s.size s.size ↔ nul (s.size == 0) true ρ = true) := by
    intro ρ hρ
    have := nul_iff s hs ρ (hcb ρ hρ) s.size (Nat.le_refl _)
    simp only [beq_self_eq_true] at this; exact this
  simp only [finalQ, Bool.or_eq_true, List.any_eq_true]
  rw [h.found]
  constructor
  · rintro (⟨i, j, hij, hj, hm⟩ | ⟨ρ, hρ, hn⟩)
    · exact ⟨i, by omega, j, hm⟩
    · rcases List.mem_cons.mp hρ with rfl | hρ'
      · exact ⟨s.size, Nat.le_refl _, s.size, (hnul ρ hρ).mpr hn⟩
      · obtain ⟨i, hi, hm⟩ := (h.live s.size (Nat.le_refl _)).mpr ⟨ρ, hρ', (hnul ρ hρ).mpr hn⟩
        exact ⟨i, by omega, s.size, hm⟩
  · rintro ⟨i, hi, j, hm⟩
    have hb := hm.bound
    have hij := hm.mono
    by_cases hj : j < s.size
    · exact Or.inl ⟨i, j, hij, hj, hm⟩
    · have hj' : j = s.size := by omega
      subst hj'
      by_cases hi' : i < s.size
      · obtain ⟨ρ, hρ, hm'⟩ := (h.live _ (Nat.le_refl _)).mp ⟨i, hi', hm⟩
        exact Or.inr ⟨ρ, List.mem_cons_of_mem _ hρ, (hnul ρ (List.mem_cons_of_mem _ hρ)).mp hm'⟩
      · have : i = s.size := by omega
        subst this
        exact Or.inr ⟨r, List.mem_cons_self .., (hnul r (List.mem_cons_self ..)).mp hm⟩

theorem inv_run : ∀ m k q, k + m = s.size → Inv s r k q →
    (runQ r (k == 0) q (s.toList.drop k) = true ↔ ∃ i ≤ s.size, ∃ j, Mt s r i j) := by
  intro m
  induction m with
  | zero =>
    intro k q hk h
    simp only [Nat.add_zero] at hk; subst hk
    rw [List.drop_of_length_le (by simp)]
    exact inv_final s hs r hr q h
  | succ m ih =>
    intro k q hk h
    have hk' : k < s.size := by omega
    rw [List.drop_eq_getElem_cons (by simpa using hk')]
    simp only [runQ, Array.getElem_toList]
    have := ih (k + 1) _ (by omega) (inv_step s hs r hr k hk' q h)
    simp only [show (k + 1 == 0) = false by simp] at this
    exact this

theorem find_eq_runQ : Regex.find r (String.ofList s.toList) = runQ r true (false, []) s.toList := by
  have hw : WF r = true := by rw [← CB_eq_WF]; exact hr
  have h0 : Inv s r 0 (false, []) := ⟨by simp, by simp, by simp⟩
  have key := inv_run s hs r hr s.size 0 (false, []) (by omega) h0
  simp only [beq_self_eq_true, List.drop_zero] at key
  apply Bool.eq_iff_iff.mpr
  rw [key]
  unfold Regex.find
  simp only [String.toList_ofList, Array.toArray_toList, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨i, hi, hne⟩
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨i, by omega, j, (ends_iff s r hw i j).mp hj⟩
  · rintro ⟨i, hi, j, hm⟩
    exact ⟨i, by omega, List.ne_nil_of_mem ((ends_iff s r hw i j).mpr hm)⟩

end

end Company.Rx
