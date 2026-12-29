import experiments.fattree.runs.trial.RegexSem

/-!
# Antimirov derivatives of regexes

On strings of digits and spaces, `Sem` is computed one character at a time by partial derivatives
(`pder`) and the test for the empty match (`nullable`), for regexes whose repetitions have bodies of
length at least one (`Prod`).
-/

namespace Company.Regions.K4.Trial

open LeanBatfish

deriving instance DecidableEq for Regex

/-- The characters of rendered AS paths. -/
def pathChars : List Char := ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', ' ']

/-- Every character of `s` is a digit or a space. -/
def DigSp (s : Array Char) : Prop := ∀ k (h : k < s.size), s[k] ∈ pathChars

/-- Repetitions have bodies of length at least one. -/
def Prod : Regex → Bool
  | .seq a b => Prod a && Prod b
  | .alt a b => Prod a && Prod b
  | .rep a _ _ => Prod a && decide (1 ≤ minLen a)
  | _ => true

theorem prod_of_simple : ∀ r, Simple r = true → Prod r = true
  | .seq a b, h => by
    simp only [Simple, Bool.and_eq_true] at h; simp [Prod, prod_of_simple a h.1, prod_of_simple b h.2]
  | .alt a b, h => by
    simp only [Simple, Bool.and_eq_true] at h; simp [Prod, prod_of_simple a h.1, prod_of_simple b h.2]
  | .rep a _ _, h => by
    simp only [Simple, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [Prod, prod_of_simple a h.1.1, h.1.2]
  | .empty, _ => rfl
  | .chars _, _ => rfl
  | .start, _ => rfl
  | .finish, _ => rfl

theorem finish_iff {s : Array Char} (hs : DigSp s) (i j : Nat) :
    j ∈ Regex.ends s .finish i ↔ j = i ∧ i = s.size := by
  simp only [Regex.ends]
  split
  · rename_i hc; simp at hc; simp [hc]
  · rename_i hc
    simp at hc
    split
    · rename_i h1
      have hm := hs i (by omega)
      split
      · rename_i h2
        exfalso
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
        have h3 := h2.1
        revert h3
        simp only [pathChars, List.mem_cons, List.not_mem_nil, or_false] at hm
        unfold_core_private "Regex.isLineTerminator"
        rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      · simp; omega
    · split
      · rename_i h2
        have hm := hs i (by omega)
        simp only [pathChars, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h <;> simp [h, hc]
      · simp; omega

/-! ## The empty match -/

def nullable (atStart atEnd : Bool) : Regex → Bool
  | .empty => true
  | .chars _ => false
  | .seq a b => nullable atStart atEnd a && nullable atStart atEnd b
  | .alt a b => nullable atStart atEnd a || nullable atStart atEnd b
  | .rep _ min _ => min == 0
  | .start => atStart
  | .finish => atEnd

theorem sem_le {s : Array Char} {r : Regex} {i j : Nat} (h : Sem s r i j) : i ≤ j := by
  have := sem_minLen r i j h; omega

theorem chain_le {s : Array Char} {a : Regex} : ∀ n i j, Chain (Sem s a) n i j → i ≤ j
  | 0, i, j, h => by simp only [Chain] at h; omega
  | n + 1, i, j, ⟨k, hk, hc⟩ => by have := sem_le hk; have := chain_le n k j hc; omega

theorem nullable_iff {s : Array Char} (hs : DigSp s) : ∀ r : Regex, Prod r = true → ∀ i,
    (Sem s r i i ↔ nullable (i == 0) (i == s.size) r = true)
  | .empty, _, i => by simp [Sem, nullable]
  | .chars c, _, i => by simp [Sem, nullable]
  | .seq a b, h, i => by
    simp only [Prod, Bool.and_eq_true] at h
    simp only [Sem, nullable, Bool.and_eq_true]
    constructor
    · rintro ⟨k, h1, h2⟩
      have := sem_le h1; have := sem_le h2
      have : k = i := by omega
      subst this
      exact ⟨(nullable_iff hs a h.1 k).mp h1, (nullable_iff hs b h.2 k).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨i, (nullable_iff hs a h.1 i).mpr h1, (nullable_iff hs b h.2 i).mpr h2⟩
  | .alt a b, h, i => by
    simp only [Prod, Bool.and_eq_true] at h
    simp only [Sem, nullable, Bool.or_eq_true]
    rw [nullable_iff hs a h.1, nullable_iff hs b h.2]
  | .rep a min max, h, i => by
    simp only [Prod, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Sem, nullable, beq_iff_eq]
    constructor
    · rintro ⟨n, hn, _, hc⟩
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨k, hk, hc⟩ := hc
        have := sem_minLen a i k hk; have := chain_le n k i hc; omega
    · intro hm; subst hm
      exact ⟨0, Nat.le_refl _, fun m _ => Nat.zero_le _, rfl⟩
  | .start, _, i => by simp [Sem, nullable]
  | .finish, _, i => by
    simp only [Sem, nullable, finish_iff hs, beq_iff_eq, true_and]

/-! ## Partial derivatives -/

def mkSeq (a b : Regex) : Regex :=
  match a with
  | .empty => b
  | a => .seq a b

theorem sem_mkSeq {s : Array Char} (a b : Regex) (i j : Nat) : Sem s (mkSeq a b) i j ↔ Sem s (.seq a b) i j := by
  cases a <;> simp [mkSeq, Sem]

theorem prod_mkSeq {a b : Regex} (ha : Prod a = true) (hb : Prod b = true) : Prod (mkSeq a b) = true := by
  cases a <;> simp_all [mkSeq, Prod]

/-- The regexes that match what is left of the matches of `r` that begin with `c`. -/
def pder (c : Char) (atStart : Bool) : Regex → List Regex
  | .chars cl => if cl.contains c then [.empty] else []
  | .seq a b => (pder c atStart a).map (fun a' => mkSeq a' b) ++
      (if nullable atStart false a then pder c atStart b else [])
  | .alt a b => pder c atStart a ++ pder c atStart b
  | .rep a min max => if max == some 0 then [] else
      (pder c atStart a).map (fun a' => mkSeq a' (.rep a (min - 1) (max.map (· - 1))))
  | _ => []

theorem prod_pder (c : Char) (st : Bool) : ∀ r, Prod r = true → ∀ r' ∈ pder c st r, Prod r' = true
  | .chars cl, _, r', h => by
    simp only [pder] at h; split at h <;> simp_all [Prod]
  | .seq a b, hp, r', h => by
    simp only [Prod, Bool.and_eq_true] at hp
    simp only [pder, List.mem_append, List.mem_map] at h
    rcases h with ⟨a', ha', rfl⟩ | h
    · exact prod_mkSeq (prod_pder c st a hp.1 a' ha') hp.2
    · split at h
      · exact prod_pder c st b hp.2 r' h
      · simp at h
  | .alt a b, hp, r', h => by
    simp only [Prod, Bool.and_eq_true] at hp
    simp only [pder, List.mem_append] at h
    rcases h with h | h
    · exact prod_pder c st a hp.1 r' h
    · exact prod_pder c st b hp.2 r' h
  | .rep a min max, hp, r', h => by
    simp only [Prod, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [pder] at h
    split at h
    · simp at h
    · simp only [List.mem_map] at h
      obtain ⟨a', ha', rfl⟩ := h
      exact prod_mkSeq (prod_pder c st a hp.1 a' ha') (by simp [Prod, hp.1, hp.2])
  | .empty, _, r', h => by simp [pder] at h
  | .start, _, r', h => by simp [pder] at h
  | .finish, _, r', h => by simp [pder] at h

/-- **One character at a time.** -/
theorem pder_iff {s : Array Char} (hs : DigSp s) {i : Nat} (hi : i < s.size) :
    ∀ r : Regex, Prod r = true → ∀ j, (Sem s r i j ∧ i < j) ↔ ∃ r' ∈ pder s[i] (i == 0) r, Sem s r' (i + 1) j
  | .empty, _, j => by simp only [Sem, pder]; simp; omega
  | .chars c, _, j => by
    simp only [Sem, pder]
    constructor
    · rintro ⟨⟨_, hc, rfl⟩, _⟩
      exact ⟨.empty, by simp [hc], rfl⟩
    · rintro ⟨r', hr', hs'⟩
      split at hr'
      · simp at hr'; subst hr'; simp only [Sem] at hs'; subst hs'
        exact ⟨⟨hi, by assumption, rfl⟩, by omega⟩
      · simp at hr'
  | .seq a b, hp, j => by
    simp only [Prod, Bool.and_eq_true] at hp
    simp only [Sem, pder, List.mem_append, List.mem_map]
    constructor
    · rintro ⟨⟨k, h1, h2⟩, hij⟩
      have := sem_le h1
      rcases Nat.lt_or_eq_of_le this with hik | hik
      · obtain ⟨a', ha', h1'⟩ := (pder_iff hs hi a hp.1 k).mp ⟨h1, hik⟩
        exact ⟨mkSeq a' b, Or.inl ⟨a', ha', rfl⟩, (sem_mkSeq a' b _ _).mpr ⟨k, h1', h2⟩⟩
      · subst hik
        have hn := (nullable_iff hs a hp.1 i).mp h1
        have : (i == s.size) = false := by simp; omega
        rw [this] at hn
        obtain ⟨b', hb', h2'⟩ := (pder_iff hs hi b hp.2 j).mp ⟨h2, hij⟩
        exact ⟨b', Or.inr (by simp [hn, hb']), h2'⟩
    · rintro ⟨r', hr', h'⟩
      rcases hr' with ⟨a', ha', rfl⟩ | hr'
      · obtain ⟨k, h1, h2⟩ := (sem_mkSeq a' b _ _).mp h'
        have hk := (pder_iff hs hi a hp.1 k).mpr ⟨a', ha', h1⟩
        have := sem_le h2
        exact ⟨⟨k, hk.1, h2⟩, by omega⟩
      · split at hr'
        · rename_i hn
          have : (i == s.size) = false := by simp; omega
          have h1 := (nullable_iff hs a hp.1 i).mpr (by rw [this]; exact hn)
          have h2 := (pder_iff hs hi b hp.2 j).mpr ⟨r', hr', h'⟩
          exact ⟨⟨i, h1, h2.1⟩, h2.2⟩
        · simp at hr'
  | .alt a b, hp, j => by
    simp only [Prod, Bool.and_eq_true] at hp
    simp only [Sem, pder, List.mem_append]
    constructor
    · rintro ⟨h | h, hij⟩
      · obtain ⟨r', h1, h2⟩ := (pder_iff hs hi a hp.1 j).mp ⟨h, hij⟩; exact ⟨r', Or.inl h1, h2⟩
      · obtain ⟨r', h1, h2⟩ := (pder_iff hs hi b hp.2 j).mp ⟨h, hij⟩; exact ⟨r', Or.inr h1, h2⟩
    · rintro ⟨r', h1 | h1, h2⟩
      · have := (pder_iff hs hi a hp.1 j).mpr ⟨r', h1, h2⟩; exact ⟨Or.inl this.1, this.2⟩
      · have := (pder_iff hs hi b hp.2 j).mpr ⟨r', h1, h2⟩; exact ⟨Or.inr this.1, this.2⟩
  | .rep a min max, hp, j => by
    simp only [Prod, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [Sem, pder]
    constructor
    · rintro ⟨⟨n, hn, hmax, hc⟩, hij⟩
      cases n with
      | zero => simp only [Chain] at hc; omega
      | succ n =>
        obtain ⟨k, hk, hc⟩ := hc
        have hik : i < k := by have := sem_minLen a i k hk; omega
        obtain ⟨a', ha', h1⟩ := (pder_iff hs hi a hp.1 k).mp ⟨hk, hik⟩
        have hm0 : (max == some 0) = false := by
          cases max with
          | none => rfl
          | some m => have := hmax m rfl; simp; omega
        simp only [hm0, Bool.false_eq_true, ↓reduceIte, List.mem_map]
        refine ⟨mkSeq a' (.rep a (min - 1) (max.map (· - 1))), ⟨a', ha', rfl⟩, ?_⟩
        refine (sem_mkSeq _ _ _ _).mpr ⟨k, h1, n, by omega, fun m hm => ?_, hc⟩
        cases max with
        | none => simp at hm
        | some m' => simp at hm; have := hmax m' rfl; omega
    · rintro ⟨r', hr', h'⟩
      split at hr'
      · simp at hr'
      · rename_i hm0
        simp only [List.mem_map] at hr'
        obtain ⟨a', ha', rfl⟩ := hr'
        obtain ⟨k, h1, n, hn, hmax, hc⟩ := (sem_mkSeq _ _ _ _).mp h'
        have hk := (pder_iff hs hi a hp.1 k).mpr ⟨a', ha', h1⟩
        refine ⟨⟨n + 1, by omega, fun m hm => ?_, k, hk.1, hc⟩, ?_⟩
        · subst hm
          have := hmax (m - 1) rfl
          simp at hm0; omega
        · have := chain_le n k j hc; omega
  | .start, _, j => by simp only [Sem, pder]; simp; omega
  | .finish, _, j => by
    simp only [Sem, pder, finish_iff hs]; simp; omega

end Company.Regions.K4.Trial
