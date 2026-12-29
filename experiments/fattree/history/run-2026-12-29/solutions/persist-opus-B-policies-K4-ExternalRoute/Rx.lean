import LeanBatfish

/-!
# Reasoning about the regex matcher

The matcher of `LeanBatfish/Data/Regex.lean` uses private helpers (`union`, `iterate`,
`isLineTerminator`) that other modules cannot unfold. Copies of them are definitionally equal,
which gives public equations for `Regex.ends`, and from them what each construct matches.
-/

namespace Trial.Rx

open LeanBatfish

def insertSorted (xs : List Nat) (x : Nat) : List Nat :=
  match xs with
  | [] => [x]
  | y :: ys => if x < y then x :: xs else if x == y then xs else y :: insertSorted ys x

def union (xs ys : List Nat) : List Nat := ys.foldl insertSorted xs

def iterate (step : Nat → List Nat) (frontier : List Nat) (min : Nat)
    (max : Option Nat) (fuel : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    if frontier.isEmpty || max == some 0 then acc
    else
      let next := frontier.foldl (fun s p => union s (step p)) []
      let min' := min - 1
      let max' := max.map (· - 1)
      let acc' := if min' == 0 then union acc next else acc
      let frontier' := if min' == 0 then next.filter (fun p => !acc.contains p) else next
      iterate step frontier' min' max' fuel acc'

def isLT (c : Char) : Bool :=
  c == '\n' || c == '\r' || c == '\u0085' || c == ' ' || c == ' '

set_option smartUnfolding false in
theorem ends_alt (s : Array Char) (a b : Regex) (i : Nat) :
    Regex.ends s (.alt a b) i = union (Regex.ends s a i) (Regex.ends s b i) := by
  rw [Regex.ends]; rfl

set_option smartUnfolding false in
theorem ends_seq (s : Array Char) (a b : Regex) (i : Nat) :
    Regex.ends s (.seq a b) i = (Regex.ends s a i).foldl (fun acc j => union acc (Regex.ends s b j)) [] := by
  rw [Regex.ends]; rfl

set_option smartUnfolding false in
theorem ends_rep (s : Array Char) (a : Regex) (mn : Nat) (mx : Option Nat) (i : Nat) :
    Regex.ends s (.rep a mn mx) i =
      iterate (Regex.ends s a) [i] mn mx (s.size + mn + 1) (if mn == 0 then [i] else []) := by
  rw [Regex.ends]; rfl

theorem ends_empty (s : Array Char) (i : Nat) : Regex.ends s .empty i = [i] := by
  rw [Regex.ends]

theorem ends_chars (s : Array Char) (c : CharClass) (i : Nat) :
    Regex.ends s (.chars c) i = if h : i < s.size then (if c.contains s[i] then [i + 1] else []) else [] := by
  rw [Regex.ends]

theorem ends_start (s : Array Char) (i : Nat) : Regex.ends s .start i = if i == 0 then [i] else [] := by
  rw [Regex.ends]

set_option smartUnfolding false in
theorem ends_finish (s : Array Char) (i : Nat) : Regex.ends s .finish i =
    if i == s.size then [i]
    else if h : i + 1 = s.size then
      if isLT s[i] && !(s[i] == '\n' && i > 0 && s[i - 1]! == '\r') then [i] else []
    else if h : i + 2 = s.size then
      if s[i] == '\r' && s[i + 1] == '\n' then [i] else []
    else [] := by
  rw [Regex.ends]; rfl

/-! ## Membership -/

theorem mem_insertSorted {xs : List Nat} {x y : Nat} : y ∈ insertSorted xs x ↔ y ∈ xs ∨ y = x := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    simp only [insertSorted]
    split
    · simp only [List.mem_cons]; grind
    · split
      · rename_i h; simp at h; subst h; simp only [List.mem_cons]; grind
      · simp only [List.mem_cons, ih]; grind

theorem mem_foldl_insert {xs ys : List Nat} {y : Nat} : y ∈ ys.foldl insertSorted xs ↔ y ∈ xs ∨ y ∈ ys := by
  induction ys generalizing xs with
  | nil => simp
  | cons z zs ih => simp only [List.foldl, ih, mem_insertSorted, List.mem_cons]; grind

theorem mem_union {xs ys : List Nat} {y : Nat} : y ∈ union xs ys ↔ y ∈ xs ∨ y ∈ ys := mem_foldl_insert

theorem mem_foldl_union {f : Nat → List Nat} {l acc : List Nat} {y : Nat} :
    y ∈ l.foldl (fun acc j => union acc (f j)) acc ↔ y ∈ acc ∨ ∃ j ∈ l, y ∈ f j := by
  induction l generalizing acc with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl, ih, mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨j, hj, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z, Or.inl rfl, h⟩
      · exact Or.inr ⟨j, Or.inr hj, h⟩
    · rintro (h | ⟨j, (rfl | hj), h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨j, hj, h⟩

@[simp] theorem mem_ends_empty {s : Array Char} {i j : Nat} : j ∈ Regex.ends s .empty i ↔ j = i := by
  simp [ends_empty]

@[simp] theorem mem_ends_chars {s : Array Char} {c : CharClass} {i j : Nat} :
    j ∈ Regex.ends s (.chars c) i ↔ ∃ h : i < s.size, c.contains s[i] = true ∧ j = i + 1 := by
  rw [ends_chars]
  split
  · rename_i h; split <;> simp_all
  · rename_i h; simp [h]

@[simp] theorem mem_ends_seq {s : Array Char} {a b : Regex} {i j : Nat} :
    j ∈ Regex.ends s (.seq a b) i ↔ ∃ k ∈ Regex.ends s a i, j ∈ Regex.ends s b k := by
  rw [ends_seq, mem_foldl_union]; simp

@[simp] theorem mem_ends_alt {s : Array Char} {a b : Regex} {i j : Nat} :
    j ∈ Regex.ends s (.alt a b) i ↔ j ∈ Regex.ends s a i ∨ j ∈ Regex.ends s b i := by
  rw [ends_alt, mem_union]

@[simp] theorem mem_ends_start {s : Array Char} {i j : Nat} :
    j ∈ Regex.ends s .start i ↔ i = 0 ∧ j = i := by
  rw [ends_start]; split <;> simp_all

/--  on strings without line terminators: the end. -/
theorem mem_ends_finish {s : Array Char} {i j : Nat} (hs : ∀ k (h : k < s.size), isLT s[k] = false ∧ s[k] ≠ '\r') :
    j ∈ Regex.ends s .finish i ↔ i = s.size ∧ j = i := by
  rw [ends_finish]
  split
  · rename_i h; simp at h; simp [h]
  · rename_i h0
    simp at h0
    split
    · rename_i h1; simp [(hs i (by omega)).1]; omega
    · split
      · rename_i h2; simp [(hs i (by omega)).2]; omega
      · simp; omega

theorem find_iff {r : Regex} {s : String} :
    r.find s = true ↔ ∃ i, i ≤ s.toList.length ∧ ∃ j, j ∈ Regex.ends s.toList.toArray r i := by
  simp only [Regex.find, List.any_eq_true, List.mem_range, List.size_toArray]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, by omega, ?_⟩
    cases e : Regex.ends s.toList.toArray r i with
    | nil => rw [e] at h; simp at h
    | cons j _ => exact ⟨j, by simp⟩
  · rintro ⟨i, hi, j, hj⟩
    refine ⟨i, by omega, ?_⟩
    cases e : Regex.ends s.toList.toArray r i with
    | nil => rw [e] at hj; simp at hj
    | cons j _ => simp

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## Parsing, checked by computation -/

def rxEq : Regex → Regex → Bool
  | .empty, .empty => true
  | .chars c, .chars d => c == d
  | .seq a b, .seq c d => rxEq a c && rxEq b d
  | .alt a b, .alt c d => rxEq a c && rxEq b d
  | .rep a m M, .rep b n N => rxEq a b && m == n && M == N
  | .start, .start => true
  | .finish, .finish => true
  | _, _ => false

theorem rxEq_eq : ∀ {a b : Regex}, rxEq a b = true → a = b
  | .empty, .empty, _ => rfl
  | .chars c, .chars d, h => by simp [rxEq] at h; rw [h]
  | .seq a b, .seq c d, h => by
    simp only [rxEq, Bool.and_eq_true] at h; rw [rxEq_eq h.1, rxEq_eq h.2]
  | .alt a b, .alt c d, h => by
    simp only [rxEq, Bool.and_eq_true] at h; rw [rxEq_eq h.1, rxEq_eq h.2]
  | .rep a m M, .rep b n N, h => by
    simp only [rxEq, Bool.and_eq_true, beq_iff_eq] at h; rw [rxEq_eq h.1.1, h.1.2, h.2]
  | .start, .start, _ => rfl
  | .finish, .finish, _ => rfl
  | .empty, .chars _, h | .empty, .seq .., h | .empty, .alt .., h | .empty, .rep .., h
  | .empty, .start, h | .empty, .finish, h => by simp [rxEq] at h
  | .chars _, .empty, h | .chars _, .seq .., h | .chars _, .alt .., h | .chars _, .rep .., h
  | .chars _, .start, h | .chars _, .finish, h => by simp [rxEq] at h
  | .seq .., .empty, h | .seq .., .chars _, h | .seq .., .alt .., h | .seq .., .rep .., h
  | .seq .., .start, h | .seq .., .finish, h => by simp [rxEq] at h
  | .alt .., .empty, h | .alt .., .chars _, h | .alt .., .seq .., h | .alt .., .rep .., h
  | .alt .., .start, h | .alt .., .finish, h => by simp [rxEq] at h
  | .rep .., .empty, h | .rep .., .chars _, h | .rep .., .seq .., h | .rep .., .alt .., h
  | .rep .., .start, h | .rep .., .finish, h => by simp [rxEq] at h
  | .start, .empty, h | .start, .chars _, h | .start, .seq .., h | .start, .alt .., h
  | .start, .rep .., h | .start, .finish, h => by simp [rxEq] at h
  | .finish, .empty, h | .finish, .chars _, h | .finish, .seq .., h | .finish, .alt .., h
  | .finish, .rep .., h | .finish, .start, h => by simp [rxEq] at h

def parsesTo (s : String) (r : Regex) : Bool :=
  match Regex.parse s with
  | .ok r' => rxEq r' r
  | .error _ => false

theorem regexFind_of {s : String} {r : Regex} (h : parsesTo s r = true) (input : String) :
    regexFind s input = .ok (r.find input) := by
  unfold parsesTo at h
  unfold regexFind
  split at h
  · rename_i r' hr; rw [hr, rxEq_eq h]; rfl
  · cases h

/-! ## Builders, in the shape the parser produces -/

/-- A sequence. -/
def sq (atoms : List Regex) : Regex := atoms.foldl .seq .empty

/-- Alternatives. -/
def alts : List Regex → Regex
  | [] => .empty
  | [a] => a
  | a :: rest => .alt a (alts rest)

def ch (c : Char) : Regex := .chars (CharClass.single c)

def lit (s : String) : List Regex := s.toList.map ch

def digit : Regex := .chars ⟨#[('0', '9')], false⟩

/-- Batfish's rendering of Cisco's `_`. -/
def bnd : Regex := alts [sq [ch ','], sq [ch '{'], sq [ch '}'], sq [.start], sq [.finish], sq [ch ' ']]

/-! ## What builders match -/

def Chain (s : Array Char) : List Regex → Nat → Nat → Prop
  | [], i, j => j = i
  | a :: as, i, j => ∃ k ∈ Regex.ends s a i, Chain s as k j

theorem mem_foldl_seq {s : Array Char} : ∀ (as : List Regex) (acc : Regex) (i j : Nat),
    j ∈ Regex.ends s (as.foldl .seq acc) i ↔ ∃ k ∈ Regex.ends s acc i, Chain s as k j
  | [], acc, i, j => by simp [Chain]
  | a :: as, acc, i, j => by
    rw [List.foldl_cons, mem_foldl_seq as (.seq acc a) i j]
    simp only [mem_ends_seq, Chain]
    constructor
    · rintro ⟨k, ⟨m, hm, hk⟩, hc⟩; exact ⟨m, hm, k, hk, hc⟩
    · rintro ⟨m, hm, k, hk, hc⟩; exact ⟨k, ⟨m, hm, hk⟩, hc⟩

@[simp] theorem mem_sq {s : Array Char} {as : List Regex} {i j : Nat} :
    j ∈ Regex.ends s (sq as) i ↔ Chain s as i j := by
  rw [sq, mem_foldl_seq]; simp

@[simp] theorem chain_nil {s : Array Char} {i j : Nat} : Chain s [] i j ↔ j = i := Iff.rfl

@[simp] theorem chain_cons {s : Array Char} {a : Regex} {as : List Regex} {i j : Nat} :
    Chain s (a :: as) i j ↔ ∃ k ∈ Regex.ends s a i, Chain s as k j := Iff.rfl

theorem chain_append {s : Array Char} : ∀ {as bs : List Regex} {i j : Nat},
    Chain s (as ++ bs) i j ↔ ∃ k, Chain s as i k ∧ Chain s bs k j
  | [], bs, i, j => by simp
  | a :: as, bs, i, j => by
    simp only [List.cons_append, chain_cons, chain_append]
    constructor
    · rintro ⟨k, hk, m, h1, h2⟩; exact ⟨m, ⟨k, hk, h1⟩, h2⟩
    · rintro ⟨m, ⟨k, hk, h1⟩, h2⟩; exact ⟨k, hk, m, h1, h2⟩

theorem contains_single {c x : Char} : (CharClass.single c).contains x = true ↔ x = c := by
  simp only [CharClass.contains, CharClass.single, bne_iff_ne, ne_eq]
  simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_false]
  constructor
  · rintro ⟨h1, h2⟩; exact Char.le_antisymm h2 h1
  · rintro rfl; exact ⟨Char.le_refl _, Char.le_refl _⟩

@[simp] theorem mem_ends_ch {s : Array Char} {c : Char} {i j : Nat} :
    j ∈ Regex.ends s (ch c) i ↔ s[i]? = some c ∧ j = i + 1 := by
  simp only [ch, mem_ends_chars, contains_single]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨by simp [h, h1], h2⟩
  · rintro ⟨h1, h2⟩
    have : i < s.size := by
      rcases Nat.lt_or_ge i s.size with h | h
      · exact h
      · simp [h] at h1
    exact ⟨this, by simpa [this] using h1, h2⟩

def isDig (c : Char) : Bool := '0' ≤ c && c ≤ '9'

@[simp] theorem mem_ends_digit {s : Array Char} {i j : Nat} :
    j ∈ Regex.ends s digit i ↔ (∃ c, s[i]? = some c ∧ isDig c = true) ∧ j = i + 1 := by
  simp only [digit, mem_ends_chars, CharClass.contains, isDig]
  simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_false]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨⟨s[i], by simp [h], h1⟩, h2⟩
  · rintro ⟨⟨c, hc, h1⟩, h2⟩
    have : i < s.size := by
      rcases Nat.lt_or_ge i s.size with h | h
      · exact h
      · simp [h] at hc
    have e : s[i] = c := by simpa [this] using hc
    exact ⟨this, e ▸ h1, h2⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## Positions in a list of characters -/

/-- `w` is found in `l` at `q`. -/
def LitAt (l : List Char) : Nat → List Char → Prop
  | _, [] => True
  | q, c :: cs => l[q]? = some c ∧ LitAt l (q + 1) cs

@[simp] theorem litAt_nil {l : List Char} {q : Nat} : LitAt l q [] ↔ True := Iff.rfl
@[simp] theorem litAt_cons {l : List Char} {q : Nat} {c : Char} {cs : List Char} :
    LitAt l q (c :: cs) ↔ l[q]? = some c ∧ LitAt l (q + 1) cs := Iff.rfl

/-- A token can start at `q`: at the start, or after a space. -/
def StartB (l : List Char) (q : Nat) : Prop := q = 0 ∨ l[q - 1]? = some ' '

/-- A token can end at `k`: at the end, or before a space. -/
def EndB (l : List Char) (k : Nat) : Prop := l[k]? = none ∨ l[k]? = some ' '

/-- Only digits and spaces. -/
def Alpha (l : List Char) : Prop := ∀ (k : Nat) (c : Char), l[k]? = some c → c = ' ' ∨ isDig c = true

theorem chain_lit {l : List Char} : ∀ {w : List Char} {rest : List Regex} {i j : Nat},
    Chain l.toArray (w.map ch ++ rest) i j ↔ LitAt l i w ∧ Chain l.toArray rest (i + w.length) j
  | [], rest, i, j => by simp
  | c :: cs, rest, i, j => by
    simp only [List.map_cons, List.cons_append, chain_cons, mem_ends_ch, List.getElem?_toArray,
      litAt_cons, List.length_cons]
    constructor
    · rintro ⟨k, ⟨h1, rfl⟩, h2⟩
      have := (chain_lit (w := cs)).mp h2
      exact ⟨⟨h1, this.1⟩, by rw [show i + (cs.length + 1) = i + 1 + cs.length by omega]; exact this.2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨i + 1, ⟨h1, rfl⟩, (chain_lit (w := cs)).mpr ⟨h2, ?_⟩⟩
      rw [show i + 1 + cs.length = i + (cs.length + 1) by omega]; exact h3

theorem lit_eq (s : String) : lit s = s.toList.map ch := rfl

theorem not_alpha {l : List Char} (ha : Alpha l) {k : Nat} {c : Char} (h : l[k]? = some c)
    (hc : c ≠ ' ') (hd : isDig c = false) : False := by
  rcases ha k c h with h1 | h1
  · exact hc h1
  · rw [hd] at h1; cases h1

theorem alpha_noLT {l : List Char} (ha : Alpha l) :
    ∀ k (h : k < l.toArray.size), isLT l.toArray[k] = false ∧ l.toArray[k] ≠ '\r' := by
  intro k h
  have hk : l[k]? = some l.toArray[k] := by simp
  rcases ha k _ hk with h1 | h1
  · rw [h1]; decide
  · generalize l.toArray[k] = c at h1
    simp only [isDig, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨h1, h2⟩ := h1
    simp only [isLT, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro e <;> subst e <;> first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

theorem mem_bnd {l : List Char} (ha : Alpha l) {i k : Nat} :
    k ∈ Regex.ends l.toArray bnd i ↔ (l[i]? = some ' ' ∧ k = i + 1) ∨ (i = 0 ∧ k = 0) ∨
      (i = l.length ∧ k = i) := by
  simp only [bnd, alts, mem_ends_alt, mem_sq, chain_cons, mem_ends_ch, List.getElem?_toArray,
    chain_nil, mem_ends_start, mem_ends_finish (alpha_noLT ha), List.size_toArray]
  constructor
  · rintro (⟨_, ⟨h, _⟩, _⟩ | ⟨_, ⟨h, _⟩, _⟩ | ⟨_, ⟨h, _⟩, _⟩ | ⟨_, ⟨h1, rfl⟩, rfl⟩ |
      ⟨_, ⟨h1, rfl⟩, rfl⟩ | ⟨_, ⟨h1, rfl⟩, rfl⟩)
    · exact (not_alpha ha h (by decide) (by decide)).elim
    · exact (not_alpha ha h (by decide) (by decide)).elim
    · exact (not_alpha ha h (by decide) (by decide)).elim
    · exact Or.inr (Or.inl ⟨h1, h1⟩)
    · exact Or.inr (Or.inr ⟨h1, rfl⟩)
    · exact Or.inl ⟨h1, rfl⟩
  · rintro (⟨h1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ⟨h1, rfl⟩, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ⟨rfl, rfl⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ⟨rfl, rfl⟩, rfl⟩))))

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

def digs (n : Nat) : List Regex := List.replicate n digit
def a174 : Regex := alts [sq (lit "174"), sq (lit "3257")]
def a2914 : Regex := alts [sq (lit "2914 6939"), sq (lit "6939 2914")]
def spEnd : Regex := alts [sq [ch ' '], sq [.finish]]

/-! ## The four classes, as positions -/

def Pos1 (l : List Char) : Prop := ∃ q, StartB l q ∧ LitAt l q "64500 ".toList ∧
  ((LitAt l (q + 6) "174".toList ∧ EndB l (q + 9)) ∨ (LitAt l (q + 6) "3257".toList ∧ EndB l (q + 10)))

def Pos2 (l : List Char) : Prop := ∃ p, l[p]? = some ' ' ∧ p + 7 ≤ l.length ∧
  ∀ k, p < k → k < l.length → ∃ c, l[k]? = some c ∧ isDig c = true

def PosX2 (l : List Char) : Prop := ∃ q, StartB l q ∧ q + 6 ≤ l.length ∧
  ∀ k, q ≤ k → k < l.length → ∃ c, l[k]? = some c ∧ isDig c = true

def Pos3 (l : List Char) : Prop := ∃ p, l[p]? = some ' ' ∧
  (LitAt l (p + 1) "2914 6939".toList ∨ LitAt l (p + 1) "6939 2914".toList) ∧ EndB l (p + 10)

def PosX3 (l : List Char) : Prop := ∃ q, StartB l q ∧
  (LitAt l q "2914 6939".toList ∨ LitAt l q "6939 2914".toList) ∧ EndB l (q + 9)

def Pos4 (l : List Char) : Prop := ∃ p, LitAt l p " 7018 ".toList ∧ ∃ c, l[p + 6]? = some c ∧ isDig c = true

def PosX4 (l : List Char) : Prop := ∃ q, StartB l q ∧ LitAt l q "7018 ".toList ∧ ∃ c, l[q + 5]? = some c

theorem mem_a174 {l : List Char} {i k : Nat} : k ∈ Regex.ends l.toArray a174 i ↔
    (LitAt l i "174".toList ∧ k = i + 3) ∨ (LitAt l i "3257".toList ∧ k = i + 4) := by
  simp only [a174, alts, mem_ends_alt, mem_sq, lit_eq]
  rw [← List.append_nil (List.map ch _), chain_lit, ← List.append_nil (List.map ch (String.toList "3257")), chain_lit]
  simp

theorem mem_a2914 {l : List Char} {i k : Nat} : k ∈ Regex.ends l.toArray a2914 i ↔
    (LitAt l i "2914 6939".toList ∨ LitAt l i "6939 2914".toList) ∧ k = i + 9 := by
  simp only [a2914, alts, mem_ends_alt, mem_sq, lit_eq]
  rw [← List.append_nil (List.map ch _), chain_lit, ← List.append_nil (List.map ch (String.toList "6939 2914")), chain_lit]
  rw [show "2914 6939".toList.length = 9 by decide, show "6939 2914".toList.length = 9 by decide]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨Or.inl a, b⟩
    · exact ⟨Or.inr a, b⟩
  · rintro ⟨a | a, b⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨a, b⟩

theorem mem_spEnd {l : List Char} (ha : Alpha l) {i k : Nat} : k ∈ Regex.ends l.toArray spEnd i ↔
    (l[i]? = some ' ' ∧ k = i + 1) ∨ (i = l.length ∧ k = i) := by
  simp [spEnd, alts, mem_ends_finish (alpha_noLT ha)]

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

def C1R : Regex := sq ([alts [sq [.start], sq [ch ' ']]] ++ lit "64500 " ++ [a174, spEnd])

theorem mem_startSp {l : List Char} {i k : Nat} :
    k ∈ Regex.ends l.toArray (alts [sq [.start], sq [ch ' ']]) i ↔ (i = 0 ∧ k = 0) ∨ (l[i]? = some ' ' ∧ k = i + 1) := by
  simp only [alts, mem_ends_alt, mem_sq, chain_cons, mem_ends_start, chain_nil, mem_ends_ch,
    List.getElem?_toArray]
  constructor
  · rintro (⟨m, ⟨h1, rfl⟩, rfl⟩ | ⟨m, ⟨h1, rfl⟩, rfl⟩)
    · exact Or.inl ⟨h1, h1⟩
    · exact Or.inr ⟨h1, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨h1, rfl⟩)
    · exact Or.inl ⟨0, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨h1, rfl⟩, rfl⟩

theorem endB_of_spEnd {l : List Char} (ha : Alpha l) {i k : Nat} (h : k ∈ Regex.ends l.toArray spEnd i) :
    EndB l i := by
  rcases (mem_spEnd ha).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inr h1
  · left; simp [h1]

theorem spEnd_of_endB {l : List Char} (ha : Alpha l) {i : Nat} (hi : i ≤ l.length) (h : EndB l i) :
    ∃ k, k ∈ Regex.ends l.toArray spEnd i := by
  rcases h with h | h
  · refine ⟨i, (mem_spEnd ha).mpr (Or.inr ⟨?_, rfl⟩)⟩
    have := List.getElem?_eq_none_iff.mp h
    omega
  · exact ⟨i + 1, (mem_spEnd ha).mpr (Or.inl ⟨h, rfl⟩)⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

@[simp] theorem str_64500s : "64500 ".toList = ['6', '4', '5', '0', '0', ' '] := rfl
@[simp] theorem str_64500 : "64500".toList = ['6', '4', '5', '0', '0'] := rfl
@[simp] theorem str_174 : "174".toList = ['1', '7', '4'] := rfl
@[simp] theorem str_3257 : "3257".toList = ['3', '2', '5', '7'] := rfl
@[simp] theorem str_2914 : "2914 6939".toList = ['2', '9', '1', '4', ' ', '6', '9', '3', '9'] := rfl
@[simp] theorem str_6939 : "6939 2914".toList = ['6', '9', '3', '9', ' ', '2', '9', '1', '4'] := rfl
@[simp] theorem str_7018s : "7018 ".toList = ['7', '0', '1', '8', ' '] := rfl
@[simp] theorem str_7018 : "7018".toList = ['7', '0', '1', '8'] := rfl
@[simp] theorem str_s7018s : " 7018 ".toList = [' ', '7', '0', '1', '8', ' '] := rfl
@[simp] theorem str_42 : "42".toList = ['4', '2'] := rfl

theorem litAt_len {l : List Char} : ∀ {w : List Char} {q : Nat}, LitAt l q w → w ≠ [] → q + w.length ≤ l.length
  | [], _, _, h => (h rfl).elim
  | [c], q, h, _ => by
    have := (List.getElem?_eq_some_iff.mp h.1).1
    simp; omega
  | c :: d :: ds, q, h, _ => by
    have := litAt_len (w := d :: ds) h.2 (by simp)
    simp at this ⊢; omega

theorem find_C1 {str : String} (ha : Alpha str.toList) : C1R.find str = true ↔ Pos1 str.toList := by
  rw [find_iff]
  generalize str.toList = l at ha ⊢
  constructor
  · rintro ⟨i, hi, j, hj⟩
    simp only [C1R, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq] at hj
    obtain ⟨k, hk, hj⟩ := hj
    rw [chain_lit] at hj
    obtain ⟨hl, m, hm, j', hj', rfl⟩ := hj
    refine ⟨k, ?_, by simpa using hl, ?_⟩
    · rcases mem_startSp.mp hk with ⟨_, rfl⟩ | ⟨h1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (by simpa using h1)
    · have he := endB_of_spEnd ha hj'
      simp only [str_64500s, List.length_cons, List.length_nil] at hm
      rcases mem_a174.mp hm with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · exact Or.inl ⟨h1, by simpa using he⟩
      · exact Or.inr ⟨h1, by simpa using he⟩
  · rintro ⟨q, hq, hl, h⟩
    have hql : q + 6 ≤ l.length := by
      simp only [str_64500s, litAt_cons] at hl
      have := hl.2.2.2.2.2.1
      have := (List.getElem?_eq_some_iff.mp this).1
      omega
    have key : ∃ j, Chain l.toArray ([a174, spEnd]) (q + 6) j := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨j, hj⟩ := spEnd_of_endB ha (litAt_len h1 (by simp)) h2
        exact ⟨j, _, mem_a174.mpr (Or.inl ⟨h1, rfl⟩), j, hj, rfl⟩
      · obtain ⟨j, hj⟩ := spEnd_of_endB ha (litAt_len h1 (by simp)) h2
        exact ⟨j, _, mem_a174.mpr (Or.inr ⟨h1, rfl⟩), j, hj, rfl⟩
    obtain ⟨j, hj⟩ := key
    have hk : ∃ i, i ≤ l.length ∧ q ∈ Regex.ends l.toArray (alts [sq [Regex.start], sq [ch ' ']]) i := by
      rcases hq with rfl | hq
      · exact ⟨0, by omega, mem_startSp.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · rcases Nat.eq_zero_or_pos q with rfl | hpos
        · exact ⟨0, by omega, mem_startSp.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · refine ⟨q - 1, by omega, mem_startSp.mpr (Or.inr ⟨hq, by omega⟩)⟩
    obtain ⟨i, hi, hk⟩ := hk
    refine ⟨i, hi, j, ?_⟩
    simp only [C1R, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq]
    exact ⟨q, hk, chain_lit.mpr ⟨by simpa using hl, by simpa using hj⟩⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## Repetitions -/

theorem iterate_nil (step : Nat → List Nat) (mn : Nat) (mx : Option Nat) :
    ∀ fuel acc, iterate step [] mn mx fuel acc = acc
  | 0, _ => rfl
  | _ + 1, _ => by simp [iterate]

theorem iterate_step (P : Nat → Prop) [DecidablePred P] (N : Nat) (hP : ∀ p, P p → p < N)
    (step : Nat → List Nat) (hs : ∀ p, step p = if P p then [p + 1] else []) :
    ∀ fuel p mn acc x, p ≤ N → (∀ y ∈ acc, y ≤ p) → N + mn + 1 ≤ fuel + p →
      (x ∈ iterate step [p] mn none fuel acc ↔ x ∈ acc ∨ (p < x ∧ p + mn ≤ x ∧ ∀ k, p ≤ k → k < x → P k))
  | 0, p, mn, acc, x, hp, _, hf => by omega
  | fuel + 1, p, mn, acc, x, hp, hacc, hf => by
    simp only [iterate, List.isEmpty_cons, Bool.false_or, reduceCtorEq, beq_iff_eq, if_false,
      Bool.false_eq_true, ite_false, List.foldl_cons, List.foldl_nil, Option.map_none]
    rw [hs p]
    by_cases hPp : P p
    · have hpN := hP p hPp
      simp only [hPp, ite_true]
      have hu : union [] [p + 1] = [p + 1] := rfl
      rw [hu]
      have hfil : [p + 1].filter (fun q => !acc.contains q) = [p + 1] := by
        simp only [List.filter_cons, List.filter_nil]
        have hnm : p + 1 ∉ acc := fun h => by have := hacc _ h; omega
        simp [hnm]
      by_cases hm : mn - 1 = 0
      · simp only [hm, ite_true, hfil]
        rw [iterate_step P N hP step hs fuel (p + 1) 0 (union acc [p + 1]) x (by omega)
          (by intro y hy; rcases mem_union.mp hy with h | h; exact Nat.le_succ_of_le (hacc y h); simp at h; omega) (by omega)]
        rw [mem_union]
        constructor
        · rintro ((h | h) | ⟨h1, _, h3⟩)
          · exact Or.inl h
          · simp at h; subst h; exact Or.inr ⟨by omega, by omega, fun k h1 h2 => by
              have : k = p := by omega
              subst this; exact hPp⟩
          · exact Or.inr ⟨by omega, by omega, fun k hk1 hk2 => by
              rcases Nat.eq_or_lt_of_le hk1 with e | e
              · subst e; exact hPp
              · exact h3 k (by omega) hk2⟩
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.eq_or_lt_of_le (show p + 1 ≤ x by omega) with e | e
            · subst e; exact Or.inl (Or.inr (by simp))
            · exact Or.inr ⟨e, by omega, fun k hk1 hk2 => h3 k (by omega) hk2⟩
      · simp only [hm, ite_false]
        rw [iterate_step P N hP step hs fuel (p + 1) (mn - 1) acc x (by omega)
          (by intro y hy; have := hacc y hy; omega) (by omega)]
        constructor
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, fun k hk1 hk2 => by
              rcases Nat.eq_or_lt_of_le hk1 with e | e
              · subst e; exact hPp
              · exact h3 k (by omega) hk2⟩
        · rintro (h | ⟨h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, fun k hk1 hk2 => h3 k (by omega) hk2⟩
    · simp only [hPp, ite_false]
      have hu : union [] [] = [] := rfl
      rw [hu]
      have : ([] : List Nat).filter (fun q => !acc.contains q) = [] := rfl
      split <;> (try rw [this]) <;> rw [iterate_nil] <;>
        (try rw [show union acc [] = acc from rfl]) <;>
        exact ⟨Or.inl, fun h => h.elim id fun ⟨h1, _, h3⟩ => absurd (h3 p (Nat.le_refl _) h1) hPp⟩

theorem mem_rep_chars {s : Array Char} {c : CharClass} {mn i j : Nat} :
    j ∈ Regex.ends s (.rep (.chars c) mn none) i ↔
      i + mn ≤ j ∧ ∀ k, i ≤ k → k < j → ∃ h : k < s.size, c.contains s[k] = true := by
  rw [ends_rep]
  have hs : ∀ p, Regex.ends s (.chars c) p =
      if (∃ h : p < s.size, c.contains s[p] = true) then [p + 1] else [] := by
    intro p
    rw [ends_chars]
    by_cases h : p < s.size
    · by_cases h2 : c.contains s[p] = true
      · simp [h, h2]
      · simp [h, h2]
    · simp [h]
  by_cases hi : i ≤ s.size
  · rw [iterate_step (fun p => ∃ h : p < s.size, c.contains s[p] = true) s.size
      (fun p ⟨h, _⟩ => h) _ hs _ i mn _ j hi
      (by intro y hy; split at hy <;> simp_all) (by omega)]
    by_cases hm : mn = 0
    · subst hm; simp only [Nat.add_zero, beq_self_eq_true, ite_true, List.mem_singleton]
      constructor
      · rintro (rfl | ⟨h1, _, h3⟩)
        · exact ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩
        · exact ⟨by omega, h3⟩
      · rintro ⟨h1, h3⟩
        rcases Nat.eq_or_lt_of_le h1 with e | e
        · exact Or.inl e.symm
        · exact Or.inr ⟨e, by omega, h3⟩
    · have : (mn == 0) = false := by simpa using hm
      simp only [this, Bool.false_eq_true, ite_false, List.not_mem_nil, false_or]
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨h2, h3⟩
      · rintro ⟨h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · have hstep : Regex.ends s (.chars c) i = [] := by
      rw [ends_chars]; simp [show ¬ i < s.size by omega]
    rw [show s.size + mn + 1 = (s.size + mn) + 1 from rfl]
    simp only [iterate, List.isEmpty_cons, Bool.false_or, reduceCtorEq, beq_iff_eq, if_false,
      Bool.false_eq_true, ite_false, List.foldl_cons, List.foldl_nil, Option.map_none, hstep]
    rw [show union [] [] = [] from rfl]
    split <;> (try simp only [List.filter_nil]) <;> rw [iterate_nil] <;>
      (try rw [show ∀ a : List Nat, union a [] = a from fun _ => rfl])
    all_goals
      by_cases hm : mn = 0
      · subst hm
        simp only [beq_self_eq_true, ite_true, List.mem_singleton, Nat.add_zero]
        constructor
        · rintro rfl; exact ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩
        · rintro ⟨h1, h3⟩
          rcases Nat.eq_or_lt_of_le h1 with e | e
          · exact e.symm
          · obtain ⟨h, _⟩ := h3 i (Nat.le_refl _) e; omega
      · simp only [hm, ite_false, List.not_mem_nil, false_iff, not_and]

        intro h1 h3
        obtain ⟨h, _⟩ := h3 i (Nat.le_refl _) (by omega); omega

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem contains_digit (x : Char) : (⟨#[('0', '9')], false⟩ : CharClass).contains x = isDig x := by
  unfold CharClass.contains isDig
  cases h : ('0' ≤ x && x ≤ '9') <;> simp_all

theorem mem_rep_digit {l : List Char} {mn i j : Nat} :
    j ∈ Regex.ends l.toArray (.rep digit mn none) i ↔
      i + mn ≤ j ∧ ∀ k, i ≤ k → k < j → ∃ c, l[k]? = some c ∧ isDig c = true := by
  rw [digit, mem_rep_chars]
  simp only [contains_digit, List.size_toArray, List.getElem_toArray]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k a b => by obtain ⟨h, hc⟩ := h2 k a b; exact ⟨_, by simp [h], hc⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k a b => ?_⟩
    obtain ⟨c, hc, hd⟩ := h2 k a b
    have hk : k < l.length := (List.getElem?_eq_some_iff.mp hc).1
    have : l[k] = c := by simpa [hk] using hc
    exact ⟨hk, this ▸ hd⟩

theorem chain_digs {l : List Char} : ∀ {n : Nat} {rest : List Regex} {i j : Nat},
    Chain l.toArray (digs n ++ rest) i j ↔
      (∀ k, i ≤ k → k < i + n → ∃ c, l[k]? = some c ∧ isDig c = true) ∧ Chain l.toArray rest (i + n) j
  | 0, rest, i, j => by simp [digs]; intro k h1 h2; omega
  | n + 1, rest, i, j => by
    simp only [digs, List.replicate_succ, List.cons_append, chain_cons, mem_ends_digit,
      List.getElem?_toArray]
    rw [show List.replicate n digit = digs n from rfl]
    constructor
    · rintro ⟨k, ⟨hc, rfl⟩, h⟩
      have := (chain_digs (n := n)).mp h
      refine ⟨fun k' h1 h2 => ?_, by rw [show i + (n + 1) = i + 1 + n by omega]; exact this.2⟩
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · subst e; exact hc
      · exact this.1 k' (by omega) (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨i + 1, ⟨h1 i (Nat.le_refl _) (by omega), rfl⟩, (chain_digs (n := n)).mpr ⟨fun k a b => h1 k (by omega) (by omega), ?_⟩⟩
      rw [show i + 1 + n = i + (n + 1) by omega]; exact h2

theorem startB_of_bnd {l : List Char} (ha : Alpha l) {i k : Nat} (hk : k ∈ Regex.ends l.toArray bnd i)
    (hlt : k < l.length) : StartB l k := by
  rcases (mem_bnd ha).mp hk with ⟨h1, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (by simpa using h1)
  · exact Or.inl rfl
  · omega

theorem endB_of_bnd {l : List Char} (ha : Alpha l) {i k : Nat} (hk : k ∈ Regex.ends l.toArray bnd i)
    (hpos : 0 < i) : EndB l i := by
  rcases (mem_bnd ha).mp hk with ⟨h1, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr h1
  · omega
  · left; simp

theorem getElem?_lt {l : List Char} {k : Nat} {c : Char} (h : l[k]? = some c) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-! ## The classes' own regexes -/

def C2R : Regex := sq ([ch ' '] ++ digs 5 ++ [.rep digit 1 none, .finish])
def C3R : Regex := sq [ch ' ', a2914, spEnd]
def C4R : Regex := sq (lit " 7018 " ++ [digit])

theorem find_C2 {str : String} (ha : Alpha str.toList) : C2R.find str = true ↔ Pos2 str.toList := by
  rw [find_iff]
  generalize str.toList = l at ha ⊢
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  simp only [C2R, mem_sq, List.cons_append, List.nil_append, chain_cons, mem_ends_ch,
    List.getElem?_toArray, chain_digs, mem_rep_digit, hfin, chain_nil]
  constructor
  · rintro ⟨i, hi, j, k, ⟨h1, rfl⟩, h2, m, ⟨h3, h4⟩, j', ⟨rfl, rfl⟩, rfl⟩
    refine ⟨i, h1, by omega, fun k a b => ?_⟩
    rcases Nat.lt_or_ge k (i + 1 + 5) with e | e
    · exact h2 k (by omega) e
    · exact h4 k e b
  · rintro ⟨p, h1, h2, h3⟩
    refine ⟨p, by have := getElem?_lt h1; omega, l.length, p + 1, ⟨h1, rfl⟩,
      fun k a b => h3 k (by omega) (by omega), l.length, ⟨by omega, fun k a b => h3 k (by omega) b⟩,
      l.length, ⟨rfl, rfl⟩, rfl⟩

theorem find_C3 {str : String} (ha : Alpha str.toList) : C3R.find str = true ↔ Pos3 str.toList := by
  rw [find_iff]
  generalize str.toList = l at ha ⊢
  simp only [C3R, mem_sq, chain_cons, mem_ends_ch, List.getElem?_toArray, mem_a2914, chain_nil]
  constructor
  · rintro ⟨i, hi, j, k, ⟨h1, rfl⟩, m, ⟨h2, rfl⟩, j', hj', rfl⟩
    exact ⟨i, h1, h2, by have := endB_of_spEnd ha hj'; simpa [Nat.add_assoc] using this⟩
  · rintro ⟨p, h1, h2, h3⟩
    have hlen : p + 10 ≤ l.length := by
      rcases h2 with h2 | h2 <;> have := litAt_len h2 (by simp) <;> simp at this <;> omega
    obtain ⟨j, hj⟩ := spEnd_of_endB ha hlen h3
    exact ⟨p, by omega, j, p + 1, ⟨h1, rfl⟩, p + 1 + 9, ⟨h2, rfl⟩, j, by simpa [Nat.add_assoc] using hj, rfl⟩

theorem find_C4 {str : String} : C4R.find str = true ↔ Pos4 str.toList := by
  rw [find_iff]
  generalize str.toList = l
  simp only [C4R, mem_sq, lit_eq, chain_lit, str_s7018s, chain_cons, mem_ends_digit,
    List.getElem?_toArray, chain_nil, List.length_cons, List.length_nil]
  constructor
  · rintro ⟨i, hi, j, h1, k, ⟨h2, rfl⟩, rfl⟩
    exact ⟨i, h1, h2⟩
  · rintro ⟨p, h1, h2⟩
    have := litAt_len h1 (by simp)
    simp at this
    exact ⟨p, by omega, _, h1, _, ⟨h2, rfl⟩, rfl⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem mid_bnd {l : List Char} (ha : Alpha l) {k m : Nat} (hk : m ∈ Regex.ends l.toArray bnd k)
    (hpos : 0 < k) (hm : m < l.length) : l[k]? = some ' ' ∧ m = k + 1 := by
  rcases (mem_bnd ha).mp hk with h | ⟨h, _⟩ | ⟨h1, h2⟩
  · exact h
  · omega
  · omega

theorem litAt_lt {l : List Char} {q : Nat} {c : Char} {cs : List Char} (h : LitAt l q (c :: cs)) :
    q < l.length := getElem?_lt h.1

def R1a : Regex := sq ([bnd] ++ lit "64500" ++ [bnd, a174, bnd])
def R1b : Regex := sq ([bnd] ++ lit "64500" ++ [bnd] ++ lit "174" ++ [bnd])
def R1c : Regex := sq ([bnd] ++ lit "64500" ++ [bnd] ++ lit "3257" ++ [bnd])
def dsp : CharClass := ⟨#[('0', '9'), (' ', ' ')], false⟩
def R1d : Regex := sq ([bnd] ++ lit "64500 " ++
  [a174, .rep (sq [ch ' ', .rep (.chars dsp) 0 none]) 0 (some 1), .finish])

theorem find_R1a {str : String} (ha : Alpha str.toList) (h : R1a.find str = true) : Pos1 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R1a, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_64500, List.length_cons, List.length_nil, mem_a174, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, n, hn, j', hj', rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  rcases hn with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
    refine ⟨q, hq', ?_, Or.inl ⟨by simpa using h1, endB_of_bnd ha hj' (by omega)⟩⟩
    simp only [litAt_cons] at hl ⊢
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hsp, trivial⟩
  · obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
    refine ⟨q, hq', ?_, Or.inr ⟨by simpa using h1, endB_of_bnd ha hj' (by omega)⟩⟩
    simp only [litAt_cons] at hl ⊢
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hsp, trivial⟩

theorem find_R1b {str : String} (ha : Alpha str.toList) (h : R1b.find str = true) : Pos1 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R1b, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_64500, str_174, List.length_cons, List.length_nil, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, h1, j', hj', rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
  refine ⟨q, hq', ?_, Or.inl ⟨by simpa using h1, endB_of_bnd ha hj' (by omega)⟩⟩
  simp only [litAt_cons] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hsp, trivial⟩

theorem find_R1c {str : String} (ha : Alpha str.toList) (h : R1c.find str = true) : Pos1 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R1c, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_64500, str_3257, List.length_cons, List.length_nil, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, h1, j', hj', rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
  refine ⟨q, hq', ?_, Or.inr ⟨by simpa using h1, endB_of_bnd ha hj' (by omega)⟩⟩
  simp only [litAt_cons] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hsp, trivial⟩

theorem iterate_max0 (step : Nat → List Nat) (F : List Nat) (mn : Nat) :
    ∀ fuel acc, iterate step F mn (some 0) fuel acc = acc
  | 0, _ => rfl
  | _ + 1, _ => by simp [iterate]

theorem mem_rep_opt {s : Array Char} {a : Regex} {i j : Nat} (h : j ∈ Regex.ends s (.rep a 0 (some 1)) i) :
    j = i ∨ j ∈ Regex.ends s a i := by
  rw [ends_rep] at h
  rw [show s.size + 0 + 1 = s.size + 1 from rfl] at h
  simp only [iterate, List.isEmpty_cons, Bool.false_or, beq_self_eq_true, ite_true, List.foldl_cons,
    List.foldl_nil, Nat.zero_sub, reduceCtorEq, Option.map_some] at h
  rw [show (some 1 == some 0) = false by decide] at h
  simp only [Bool.false_eq_true, ite_false, show 1 - 1 = 0 from rfl] at h
  rw [iterate_max0] at h
  rcases mem_union.mp h with h | h
  · left; simpa using h
  · rcases mem_union.mp h with h | h
    · simp at h
    · exact Or.inr h

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem litAt_append {l : List Char} : ∀ {a b : List Char} {q : Nat},
    LitAt l q (a ++ b) ↔ LitAt l q a ∧ LitAt l (q + a.length) b
  | [], b, q => by simp
  | c :: cs, b, q => by
    simp only [List.cons_append, litAt_cons, litAt_append, List.length_cons]
    rw [show q + 1 + cs.length = q + (cs.length + 1) by omega]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

theorem find_R1d {str : String} (ha : Alpha str.toList) (h : R1d.find str = true) : Pos1 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  simp only [R1d, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_64500s, List.length_cons, List.length_nil, mem_a174, chain_nil, hfin] at hj
  obtain ⟨q, hq, hl, n, hn, j', hj', j'', ⟨rfl, rfl⟩, rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  have hend : EndB l n := by
    rcases mem_rep_opt hj' with rfl | hx
    · left; simp
    · simp only [mem_sq, chain_cons, mem_ends_ch, List.getElem?_toArray] at hx
      obtain ⟨_, ⟨h1, _⟩, _⟩ := hx
      exact Or.inr h1
  rcases hn with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · exact ⟨q, hq', hl, Or.inl ⟨h1, by simpa using hend⟩⟩
  · exact ⟨q, hq', hl, Or.inr ⟨h1, by simpa using hend⟩⟩

def R2a : Regex := sq ([bnd] ++ digs 5 ++ [.rep digit 1 none, .finish])
def d19 : CharClass := ⟨#[('1', '9')], false⟩
def R2b : Regex := sq ([bnd, .chars d19, .rep digit 0 none] ++ digs 5 ++ [.finish])

theorem find_R2a {str : String} (ha : Alpha str.toList) (h : R2a.find str = true) : PosX2 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  simp only [R2a, mem_sq, List.cons_append, List.nil_append, chain_cons, chain_digs, mem_rep_digit,
    hfin, chain_nil] at hj
  obtain ⟨q, hq, h1, m, ⟨h2, h3⟩, j', ⟨rfl, rfl⟩, rfl⟩ := hj
  have hlt : q < l.length := by obtain ⟨c, hc, _⟩ := h1 q (Nat.le_refl _) (by omega); exact getElem?_lt hc
  refine ⟨q, startB_of_bnd ha hq hlt, by omega, fun k a b => ?_⟩
  rcases Nat.lt_or_ge k (q + 5) with e | e
  · exact h1 k a e
  · exact h3 k e b

theorem d19_dig {x : Char} (h : d19.contains x = true) : isDig x = true := by
  unfold CharClass.contains d19 at h
  unfold isDig
  simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq,
    Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨Char.le_trans (by decide) h.1, h.2⟩

theorem find_R2b {str : String} (ha : Alpha str.toList) (h : R2b.find str = true) : PosX2 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  simp only [R2b, mem_sq, List.cons_append, List.nil_append, chain_cons, chain_digs, mem_rep_digit,
    hfin, chain_nil, mem_ends_chars, List.size_toArray] at hj
  obtain ⟨q, hq, m, ⟨hlt, hc, rfl⟩, n, ⟨h2, h3⟩, h4, j', ⟨h5, rfl⟩, rfl⟩ := hj
  refine ⟨q, startB_of_bnd ha hq hlt, by omega, fun k a b => ?_⟩
  rcases Nat.eq_or_lt_of_le a with e | e
  · subst e; exact ⟨_, by simp [hlt], d19_dig hc⟩
  · rcases Nat.lt_or_ge k n with e2 | e2
    · exact h3 k (by omega) e2
    · exact h4 k e2 (by omega)

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

def R3a : Regex := sq ([bnd] ++ lit "2914" ++ [bnd] ++ lit "6939" ++ [bnd])
def R3b : Regex := sq ([bnd] ++ lit "6939" ++ [bnd] ++ lit "2914" ++ [bnd])
def nd : CharClass := ⟨#[('0', '9')], true⟩
def R3c : Regex := sq [.chars nd, a2914, spEnd]
def R3d : Regex := sq [bnd, a2914, bnd]

@[simp] theorem str_2914' : "2914".toList = ['2', '9', '1', '4'] := rfl
@[simp] theorem str_6939' : "6939".toList = ['6', '9', '3', '9'] := rfl

theorem find_R3a {str : String} (ha : Alpha str.toList) (h : R3a.find str = true) : PosX3 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R3a, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_2914', str_6939', List.length_cons, List.length_nil, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, h1, j', hj', rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
  refine ⟨q, hq', Or.inl ?_, endB_of_bnd ha hj' (by omega)⟩
  simp only [litAt_cons] at hl h1 ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hsp, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, trivial⟩

theorem find_R3b {str : String} (ha : Alpha str.toList) (h : R3b.find str = true) : PosX3 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R3b, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_2914', str_6939', List.length_cons, List.length_nil, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, h1, j', hj', rfl⟩ := hj
  have hq' := startB_of_bnd ha hq (litAt_lt hl)
  obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (litAt_lt h1)
  refine ⟨q, hq', Or.inr ?_, endB_of_bnd ha hj' (by omega)⟩
  simp only [litAt_cons] at hl h1 ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hsp, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, trivial⟩

theorem nd_sp {l : List Char} (ha : Alpha l) {k : Nat} (h : k < l.length) (hc : nd.contains l[k] = true) :
    l[k]? = some ' ' := by
  rcases ha k l[k] (by simp [h]) with e | e
  · simp [h, e]
  · exfalso
    unfold CharClass.contains nd at hc
    unfold isDig at e
    simp only [List.any_toArray, List.any_cons, List.any_nil, Bool.or_false, bne_iff_ne, ne_eq] at hc
    rw [e] at hc; simp at hc

theorem find_R3c {str : String} (ha : Alpha str.toList) (h : R3c.find str = true) : Pos3 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R3c, mem_sq, chain_cons, mem_ends_chars, List.size_toArray, List.getElem_toArray,
    mem_a2914, chain_nil] at hj
  obtain ⟨k, ⟨hlt, hc, rfl⟩, m, ⟨h2, rfl⟩, j', hj', rfl⟩ := hj
  exact ⟨i, nd_sp ha hlt hc, h2, by have := endB_of_spEnd ha hj'; simpa [Nat.add_assoc] using this⟩

theorem find_R3d {str : String} (ha : Alpha str.toList) (h : R3d.find str = true) : PosX3 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R3d, mem_sq, chain_cons, mem_a2914, chain_nil] at hj
  obtain ⟨q, hq, m, ⟨h2, rfl⟩, j', hj', rfl⟩ := hj
  have hlt : q < l.length := by rcases h2 with h2 | h2 <;> exact litAt_lt h2
  exact ⟨q, startB_of_bnd ha hq hlt, h2, endB_of_bnd ha hj' (by omega)⟩

def R4a : Regex := sq ([bnd] ++ lit "7018 " ++ [.chars CharClass.dot])
def R4b : Regex := sq ([bnd] ++ lit "7018" ++ [bnd, .rep digit 1 none, bnd])
def R4c : Regex := sq ([bnd] ++ lit "7018" ++ [.rep (sq [ch ' ', .rep digit 1 none]) 1 none, .finish])

theorem find_R4a {str : String} (ha : Alpha str.toList) (h : R4a.find str = true) : PosX4 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R4a, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_7018s, List.length_cons, List.length_nil, mem_ends_chars, List.size_toArray, chain_nil] at hj
  obtain ⟨q, hq, hl, j', ⟨hlt, _, rfl⟩, rfl⟩ := hj
  have h5 : q + 5 < l.length := by omega
  exact ⟨q, startB_of_bnd ha hq (litAt_lt hl), hl, l[q + 5], by simp [h5]⟩

theorem find_R4b {str : String} (ha : Alpha str.toList) (h : R4b.find str = true) : PosX4 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R4b, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_7018, List.length_cons, List.length_nil, mem_rep_digit, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, n, ⟨h1, h2⟩, j', _, rfl⟩ := hj
  obtain ⟨c, hc, _⟩ := h2 m (Nat.le_refl _) (by omega)
  obtain ⟨hsp, rfl⟩ := mid_bnd ha hm (by omega) (getElem?_lt hc)
  refine ⟨q, startB_of_bnd ha hq (litAt_lt hl), ?_, c, hc⟩
  simp only [litAt_cons] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hsp, trivial⟩

theorem rep_first {s : Array Char} {a : Regex} {i j : Nat} (h : j ∈ Regex.ends s (.rep a 1 none) i) :
    ∃ k, k ∈ Regex.ends s a i := by
  rw [ends_rep] at h
  cases e : Regex.ends s a i with
  | cons k _ => exact ⟨k, by simp⟩
  | nil =>
    exfalso
    rw [show s.size + 1 + 1 = (s.size + 1) + 1 from rfl] at h
    simp [iterate, e, union] at h

theorem find_R4c {str : String} (ha : Alpha str.toList) (h : R4c.find str = true) : PosX4 str.toList := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [R4c, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_7018, List.length_cons, List.length_nil, chain_nil] at hj
  obtain ⟨q, hq, hl, m, hm, _⟩ := hj
  obtain ⟨k, hk⟩ := rep_first hm
  simp only [mem_sq, chain_cons, mem_ends_ch, List.getElem?_toArray, mem_rep_digit, chain_nil] at hk
  obtain ⟨_, ⟨hsp, rfl⟩, k', ⟨h1, h2⟩, rfl⟩ := hk
  obtain ⟨c, hc, _⟩ := h2 (q + 4 + 1) (Nat.le_refl _) (by omega)
  refine ⟨q, startB_of_bnd ha hq (litAt_lt hl), ?_, c, hc⟩
  simp only [litAt_cons] at hl ⊢
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hsp, trivial⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

def DR (k : Nat) : Regex := sq ([bnd] ++ digs k ++ [.finish])
def RI : Regex := sq ([bnd] ++ lit "42" ++ digs 8 ++ [bnd])
def Rdot : Regex := sq [.rep (.chars CharClass.dot) 0 none]

/-- The last `k` characters are digits, after a token boundary. -/
def DigEnd (k : Nat) (l : List Char) : Prop := ∃ q, StartB l q ∧ q + k = l.length ∧
  ∀ m, q ≤ m → m < l.length → ∃ c, l[m]? = some c ∧ isDig c = true

theorem find_DR {str : String} (ha : Alpha str.toList) {k : Nat} (hk : 0 < k) :
    (DR k).find str = true ↔ DigEnd k str.toList := by
  rw [find_iff]
  generalize str.toList = l at ha ⊢
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  simp only [DR, mem_sq, List.cons_append, List.nil_append, chain_cons, chain_digs, hfin, chain_nil]
  constructor
  · rintro ⟨i, hi, j, q, hq, h1, j', ⟨h2, rfl⟩, rfl⟩
    have hlt : q < l.length := by omega
    exact ⟨q, startB_of_bnd ha hq hlt, h2, fun m a b => h1 m a (by omega)⟩
  · rintro ⟨q, hq, h1, h2⟩
    have hlt : q < l.length := by omega
    have hb : ∃ i, i ≤ l.length ∧ q ∈ Regex.ends l.toArray bnd i := by
      rcases hq with rfl | hq
      · exact ⟨0, by omega, (mem_bnd ha).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · rcases Nat.eq_zero_or_pos q with rfl | hpos
        · exact ⟨0, by omega, (mem_bnd ha).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨q - 1, by omega, (mem_bnd ha).mpr (Or.inl ⟨hq, by omega⟩)⟩
    obtain ⟨i, hi, hb⟩ := hb
    exact ⟨i, hi, q + k, q, hb, fun m a b => h2 m a (by omega), q + k, ⟨h1, rfl⟩, rfl⟩

theorem find_RI {str : String} (ha : Alpha str.toList) (h : RI.find str = true) :
    ∃ q, StartB str.toList q ∧ LitAt str.toList q ['4', '2'] ∧
      (∀ m, q + 2 ≤ m → m < q + 10 → ∃ c, str.toList[m]? = some c ∧ isDig c = true) ∧
      EndB str.toList (q + 10) := by
  rw [find_iff] at h
  generalize str.toList = l at ha h
  obtain ⟨i, hi, j, hj⟩ := h
  simp only [RI, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_42, List.length_cons, List.length_nil, chain_digs, chain_nil] at hj
  obtain ⟨q, hq, hl, h1, j', hj', rfl⟩ := hj
  exact ⟨q, startB_of_bnd ha hq (litAt_lt hl), hl, fun m a b => h1 m (by omega) (by omega),
    endB_of_bnd ha hj' (by omega)⟩

theorem find_Rdot (str : String) : Rdot.find str = true := by
  rw [find_iff]
  refine ⟨0, Nat.zero_le _, 0, ?_⟩
  simp only [Rdot, mem_sq, chain_cons, mem_rep_chars, chain_nil]
  exact ⟨0, ⟨Nat.le_refl _, fun k h1 h2 => by omega⟩, rfl⟩

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## Paths: network ASes `π` in front of the announced path `w` -/

structure PiOk (π : List Char) : Prop where
  alpha : Alpha π
  last : π ≠ [] → π[π.length - 1]? = some ' '
  start : ∀ q, q < π.length → StartB π q → π[q]? = some '4'

structure WOk (w : List Char) : Prop where
  alpha : Alpha w
  head : LitAt w 0 ['6', '4', '5', '0', '0']
  five : EndB w 5
  sp : ∀ k, w[k]? = some ' ' → ∃ c, w[k + 1]? = some c ∧ isDig c = true

section
variable {π w : List Char}

theorem gl (k : Nat) (h : k < π.length) : (π ++ w)[k]? = π[k]? := List.getElem?_append_left h
theorem gr (k : Nat) : (π ++ w)[π.length + k]? = w[k]? := by
  rw [List.getElem?_append_right (by omega)]; simp

theorem alpha_app (hp : PiOk π) (hw : WOk w) : Alpha (π ++ w) := by
  intro k c h
  rcases Nat.lt_or_ge k π.length with e | e
  · rw [gl k e] at h; exact hp.alpha k c h
  · obtain ⟨k', rfl⟩ : ∃ k', k = π.length + k' := ⟨k - π.length, by omega⟩
    rw [gr] at h; exact hw.alpha k' c h

theorem litAt_shift : ∀ {xs : List Char} {q : Nat}, LitAt (π ++ w) (π.length + q) xs ↔ LitAt w q xs
  | [], q => by simp
  | c :: cs, q => by
    simp only [litAt_cons, gr]
    rw [show π.length + q + 1 = π.length + (q + 1) by omega, litAt_shift]

theorem endB_shift {k : Nat} : EndB (π ++ w) (π.length + k) ↔ EndB w k := by
  simp only [EndB, gr]

theorem startB_shift (hp : PiOk π) {q : Nat} : StartB (π ++ w) (π.length + q) ↔ StartB w q := by
  constructor
  · rintro (h | h)
    · left; omega
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact Or.inl rfl
      · right; rw [show π.length + q - 1 = π.length + (q - 1) by omega, gr] at h; exact h
  · intro hsw
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · by_cases hπ : π = []
      · subst hπ; left; rfl
      · right
        have hl : 0 < π.length := List.length_pos_iff.mpr hπ
        rw [show π.length + 0 - 1 = π.length - 1 by omega, gl _ (by omega)]
        exact hp.last hπ
    · rcases hsw with h | h
      · omega
      · right; rw [show π.length + q - 1 = π.length + (q - 1) by omega, gr]; exact h

theorem in_pi (hp : PiOk π) {q : Nat} (hs : StartB (π ++ w) q) (hq : q < π.length) :
    (π ++ w)[q]? = some '4' := by
  rw [gl q hq]
  refine hp.start q hq ?_
  rcases hs with h | h
  · exact Or.inl h
  · rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exact Or.inl rfl
    · right; rw [gl _ (by omega)] at h; exact h

theorem split_pos {q : Nat} (h : π.length ≤ q) : ∃ q', q = π.length + q' := ⟨q - π.length, by omega⟩

theorem pos1_split (hp : PiOk π) (hw : WOk w) : Pos1 (π ++ w) ↔ Pos1 w := by
  constructor
  · rintro ⟨q, hs, hl, h⟩
    rcases Nat.lt_or_ge q π.length with e | e
    · have := in_pi hp hs e
      have h6 : (π ++ w)[q]? = some '6' := by simp only [str_64500s, litAt_cons] at hl; exact hl.1
      rw [h6] at this; simp at this
    · obtain ⟨q', rfl⟩ := split_pos e
      refine ⟨q', (startB_shift hp).mp hs, litAt_shift.mp hl, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨litAt_shift.mp (by rw [show π.length + q' + 6 = π.length + (q' + 6) by omega] at h1; exact h1),
          endB_shift.mp (by rw [show π.length + q' + 9 = π.length + (q' + 9) by omega] at h2; exact h2)⟩
      · refine Or.inr ⟨litAt_shift.mp (by rw [show π.length + q' + 6 = π.length + (q' + 6) by omega] at h1; exact h1),
          endB_shift.mp (by rw [show π.length + q' + 10 = π.length + (q' + 10) by omega] at h2; exact h2)⟩
  · rintro ⟨q, hs, hl, h⟩
    refine ⟨π.length + q, (startB_shift hp).mpr hs, litAt_shift.mpr hl, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [show π.length + q + 6 = π.length + (q + 6) by omega]; exact litAt_shift.mpr h1
      · rw [show π.length + q + 9 = π.length + (q + 9) by omega]; exact endB_shift.mpr h2
    · refine Or.inr ⟨?_, ?_⟩
      · rw [show π.length + q + 6 = π.length + (q + 6) by omega]; exact litAt_shift.mpr h1
      · rw [show π.length + q + 10 = π.length + (q + 10) by omega]; exact endB_shift.mpr h2

end

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

section
variable {π w : List Char}

theorem w5_not_dig (hw : WOk w) (h : ∃ c, w[5]? = some c ∧ isDig c = true) : False := by
  obtain ⟨c, hc, hd⟩ := h
  rcases hw.five with e | e <;> rw [e] at hc <;> simp at hc
  subst hc; simp [isDig] at hd

theorem pi_last_sp (hp : PiOk π) (hn : 0 < π.length) : (π ++ w)[π.length - 1]? = some ' ' := by
  rw [gl _ (by omega)]; exact hp.last (by intro e; subst e; simp at hn)

theorem pos2_split (hp : PiOk π) (hw : WOk w) : Pos2 (π ++ w) ↔ Pos2 w := by
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    simp only [List.length_append] at h2 h3
    rcases Nat.lt_or_ge p π.length with e | e
    · exfalso
      have hsp := pi_last_sp (w := w) hp (by omega)
      rcases Nat.eq_or_lt_of_le (show p ≤ π.length - 1 by omega) with e2 | e2
      · -- the space ending π: w is all digits, at least six
        apply w5_not_dig hw
        have := h3 (π.length + 5) (by omega) (by omega)
        rwa [gr] at this
      · obtain ⟨c, hc, hd⟩ := h3 (π.length - 1) e2 (by omega)
        rw [hsp] at hc; cases hc; simp [isDig] at hd
    · obtain ⟨p', rfl⟩ := split_pos e
      refine ⟨p', by rwa [gr] at h1, by omega, fun k a b => ?_⟩
      have := h3 (π.length + k) (by omega) (by omega)
      rwa [gr] at this
  · rintro ⟨p, h1, h2, h3⟩
    refine ⟨π.length + p, by rw [gr]; exact h1, by simp; omega, fun k a b => ?_⟩
    simp only [List.length_append] at b
    obtain ⟨k', rfl⟩ := split_pos (show π.length ≤ k by omega)
    rw [gr]; exact h3 k' (by omega) (by omega)

theorem pos3_split (hp : PiOk π) (hw : WOk w) : Pos3 (π ++ w) ↔ Pos3 w := by
  have hw0 := hw.head
  simp only [litAt_cons] at hw0
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    rcases Nat.lt_or_ge (p + 1) π.length with e | e
    · exfalso
      have := in_pi hp (Or.inr (by simpa using h1)) e
      rcases h2 with h2 | h2 <;> simp only [str_2914, str_6939, litAt_cons] at h2 <;>
        rw [h2.1] at this <;> simp at this
    · rcases Nat.eq_or_lt_of_le e with e2 | e2
      · exfalso
        rcases h2 with h2 | h2 <;> simp only [str_2914, str_6939, litAt_cons] at h2
        · have := h2.1; rw [← e2, show π.length = π.length + 0 from rfl, gr, hw0.1] at this; simp at this
        · have := h2.2.1; rw [← e2, gr, hw0.2.1] at this; simp at this
      · obtain ⟨p', rfl⟩ := split_pos (show π.length ≤ p by omega)
        refine ⟨p', by rwa [gr] at h1, ?_, ?_⟩
        · rw [show π.length + p' + 1 = π.length + (p' + 1) by omega] at h2
          rcases h2 with h2 | h2
          · exact Or.inl (litAt_shift.mp h2)
          · exact Or.inr (litAt_shift.mp h2)
        · rw [show π.length + p' + 10 = π.length + (p' + 10) by omega] at h3; exact endB_shift.mp h3
  · rintro ⟨p, h1, h2, h3⟩
    refine ⟨π.length + p, by rw [gr]; exact h1, ?_, ?_⟩
    · rw [show π.length + p + 1 = π.length + (p + 1) by omega]
      rcases h2 with h2 | h2
      · exact Or.inl (litAt_shift.mpr h2)
      · exact Or.inr (litAt_shift.mpr h2)
    · rw [show π.length + p + 10 = π.length + (p + 10) by omega]; exact endB_shift.mpr h3

theorem pos4_split (hp : PiOk π) (hw : WOk w) : Pos4 (π ++ w) ↔ Pos4 w := by
  have hw0 := hw.head
  simp only [litAt_cons] at hw0
  constructor
  · rintro ⟨p, h1, c, h2, h3⟩
    simp only [str_s7018s, litAt_cons] at h1
    rcases Nat.lt_or_ge (p + 1) π.length with e | e
    · exfalso
      have := in_pi hp (Or.inr (by simpa using h1.1)) e
      rw [h1.2.1] at this; simp at this
    · rcases Nat.eq_or_lt_of_le e with e2 | e2
      · exfalso
        have := h1.2.1; rw [← e2, show π.length = π.length + 0 from rfl, gr, hw0.1] at this; simp at this
      · obtain ⟨p', rfl⟩ := split_pos (show π.length ≤ p by omega)
        refine ⟨p', ?_, c, by rw [show π.length + p' + 6 = π.length + (p' + 6) by omega, gr] at h2; exact h2, h3⟩
        simp only [str_s7018s, litAt_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
        · have := h1.1; rwa [gr] at this
        · have := h1.2.1; rwa [show π.length + p' + 1 = π.length + (p' + 1) by omega, gr] at this
        · have := h1.2.2.1; rwa [show π.length + p' + 1 + 1 = π.length + (p' + 1 + 1) by omega, gr] at this
        · have := h1.2.2.2.1; rwa [show π.length + p' + 1 + 1 + 1 = π.length + (p' + 1 + 1 + 1) by omega, gr] at this
        · have := h1.2.2.2.2.1; rwa [show π.length + p' + 1 + 1 + 1 + 1 = π.length + (p' + 1 + 1 + 1 + 1) by omega, gr] at this
        · have := h1.2.2.2.2.2.1; rwa [show π.length + p' + 1 + 1 + 1 + 1 + 1 = π.length + (p' + 1 + 1 + 1 + 1 + 1) by omega, gr] at this
  · rintro ⟨p, h1, c, h2, h3⟩
    refine ⟨π.length + p, litAt_shift.mpr h1, c, ?_, h3⟩
    rw [show π.length + p + 6 = π.length + (p + 6) by omega, gr]; exact h2

end

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

section
variable {π w : List Char}

/-- A token start in `π ++ w` at or after `π` that is not the start of `w` follows a space of `w`. -/
theorem start_in_w (hp : PiOk π) {q' : Nat} (hs : StartB (π ++ w) (π.length + q')) (hq : 0 < q') :
    w[q' - 1]? = some ' ' := by
  rcases (startB_shift hp).mp hs with h | h
  · omega
  · exact h

theorem posX2_split (hp : PiOk π) (hw : WOk w) (h : PosX2 (π ++ w)) : Pos2 w := by
  obtain ⟨q, hs, h2, h3⟩ := h
  simp only [List.length_append] at h2 h3
  rcases Nat.lt_or_ge q π.length with e | e
  · exfalso
    have h4 := in_pi hp hs e
    have hsp := pi_last_sp (w := w) hp (by omega)
    rcases Nat.eq_or_lt_of_le (show q ≤ π.length - 1 by omega) with e2 | e2
    · rw [e2, hsp] at h4; cases h4
    · obtain ⟨c, hc, hd⟩ := h3 (π.length - 1) (by omega) (by omega)
      rw [hsp] at hc; cases hc; simp [isDig] at hd
  · obtain ⟨q', rfl⟩ := split_pos e
    rcases Nat.eq_zero_or_pos q' with rfl | hq
    · exfalso; apply w5_not_dig hw
      have := h3 (π.length + 5) (by omega) (by omega); rwa [gr] at this
    · refine ⟨q' - 1, start_in_w hp hs hq, by omega, fun k a b => ?_⟩
      have := h3 (π.length + k) (by omega) (by omega); rwa [gr] at this

theorem posX3_split (hp : PiOk π) (hw : WOk w) (h : PosX3 (π ++ w)) : Pos3 w := by
  have hw0 := hw.head
  simp only [litAt_cons] at hw0
  obtain ⟨q, hs, h2, h3⟩ := h
  rcases Nat.lt_or_ge q π.length with e | e
  · exfalso
    have := in_pi hp hs e
    rcases h2 with h2 | h2 <;> simp only [str_2914, str_6939, litAt_cons] at h2 <;>
      rw [h2.1] at this <;> simp at this
  · obtain ⟨q', rfl⟩ := split_pos e
    rcases Nat.eq_zero_or_pos q' with rfl | hq
    · exfalso
      rcases h2 with h2 | h2 <;> simp only [str_2914, str_6939, litAt_cons] at h2
      · have := h2.1; rw [gr, hw0.1] at this; simp at this
      · have := h2.2.1; rw [show π.length + 0 + 1 = π.length + 1 by omega, gr, hw0.2.1] at this; simp at this
    · refine ⟨q' - 1, start_in_w hp hs hq, ?_, ?_⟩
      · rw [show q' - 1 + 1 = q' by omega]
        rcases h2 with h2 | h2
        · exact Or.inl (litAt_shift.mp h2)
        · exact Or.inr (litAt_shift.mp h2)
      · rw [show q' - 1 + 10 = q' + 9 by omega]
        rw [show π.length + q' + 9 = π.length + (q' + 9) by omega] at h3; exact endB_shift.mp h3

theorem posX4_split (hp : PiOk π) (hw : WOk w) (h : PosX4 (π ++ w)) : Pos4 w := by
  have hw0 := hw.head
  simp only [litAt_cons] at hw0
  obtain ⟨q, hs, h2, c, h3⟩ := h
  rcases Nat.lt_or_ge q π.length with e | e
  · exfalso
    have := in_pi hp hs e
    simp only [str_7018s, litAt_cons] at h2
    rw [h2.1] at this; simp at this
  · obtain ⟨q', rfl⟩ := split_pos e
    rcases Nat.eq_zero_or_pos q' with rfl | hq
    · exfalso
      simp only [str_7018s, litAt_cons] at h2
      have := h2.1; rw [gr, hw0.1] at this; simp at this
    · have hl := litAt_shift.mp h2
      have hsp : w[q' + 4]? = some ' ' := by simp only [str_7018s, litAt_cons] at hl; exact hl.2.2.2.2.1
      obtain ⟨c', hc', hd'⟩ := hw.sp _ hsp
      refine ⟨q' - 1, ?_, c', by rw [show q' - 1 + 6 = q' + 4 + 1 by omega]; exact hc', hd'⟩
      simp only [str_s7018s, litAt_cons]
      simp only [str_7018s, litAt_cons] at hl
      refine ⟨start_in_w hp hs hq, ?_⟩
      rw [show q' - 1 + 1 = q' by omega]
      exact hl

theorem digEnd_split (hp : PiOk π) (hw : WOk w) {k : Nat} (hk : k ≤ 5) (h : DigEnd k (π ++ w)) : ¬ Pos2 w := by
  obtain ⟨q, hs, h2, h3⟩ := h
  have hw5 : 5 ≤ w.length := by
    have := hw.head; simp only [litAt_cons] at this
    have := getElem?_lt this.2.2.2.2.1; omega
  simp only [List.length_append] at h2 h3
  obtain ⟨q', rfl⟩ := split_pos (show π.length ≤ q by omega)
  rintro ⟨p, h4, h5, h6⟩
  rcases Nat.eq_zero_or_pos q' with rfl | hq
  · omega
  · have := start_in_w hp hs hq
    obtain ⟨c, hc, hd⟩ := h6 (q' - 1) (by omega) (by omega)
    rw [this] at hc; cases hc; simp [isDig] at hd

theorem last_token (hw : WOk w) : ∃ q, StartB w q ∧ q < w.length ∧
    ∀ m, q ≤ m → m < w.length → ∃ c, w[m]? = some c ∧ isDig c = true := by
  have key : ∀ n, n ≤ w.length → (∀ m, n ≤ m → m < w.length → ∃ c, w[m]? = some c ∧ isDig c = true) →
      ∃ q, q ≤ n ∧ StartB w q ∧ ∀ m, q ≤ m → m < w.length → ∃ c, w[m]? = some c ∧ isDig c = true := by
    intro n
    induction n with
    | zero => intro _ h; exact ⟨0, Nat.le_refl _, Or.inl rfl, h⟩
    | succ n ih =>
      intro hn h
      have hc : w[n]? = some w[n] := List.getElem?_eq_getElem (by omega)
      rcases hw.alpha n _ hc with e | e
      · exact ⟨n + 1, Nat.le_refl _, Or.inr (by simpa [e] using hc), h⟩
      · obtain ⟨q, hq, h1, h2⟩ := ih (by omega) (fun m a b => by
          rcases Nat.eq_or_lt_of_le a with e2 | e2
          · subst e2; exact ⟨_, hc, e⟩
          · exact h m e2 b)
        exact ⟨q, by omega, h1, h2⟩
  obtain ⟨q, hq, h1, h2⟩ := key w.length (Nat.le_refl _) (fun m a b => by omega)
  refine ⟨q, h1, ?_, h2⟩
  rcases Nat.lt_or_ge q w.length with e | e
  · exact e
  · exfalso
    have hq' : q = w.length := by omega
    rcases h1 with h1 | h1
    · have := hw.head; simp only [litAt_cons] at this; have := getElem?_lt this.1; omega
    · obtain ⟨c, hc, _⟩ := hw.sp _ h1
      have := getElem?_lt hc
      have : q ≥ 1 := by
        rcases Nat.eq_zero_or_pos q with e0 | e0
        · subst e0; have := hw.head; simp only [litAt_cons] at this; have := getElem?_lt this.1; omega
        · exact e0
      omega

theorem digEnd_of_not_pos2 (hp : PiOk π) (hw : WOk w) (h : ¬ Pos2 w) :
    ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ DigEnd k (π ++ w) := by
  obtain ⟨q, hs, hq, hd⟩ := last_token hw
  refine ⟨w.length - q, by omega, ?_, π.length + q, (startB_shift hp).mpr hs, by simp; omega, fun m a b => ?_⟩
  · refine Classical.byContradiction fun hk => ?_
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · apply w5_not_dig hw; exact hd 5 (Nat.zero_le _) (by omega)
    · rcases hs with hs | hs
      · omega
      · exact h ⟨q - 1, hs, by omega, fun k a b => hd k (by omega) b⟩
  · simp only [List.length_append] at b
    obtain ⟨m', rfl⟩ := split_pos (show π.length ≤ m by omega)
    rw [gr]; exact hd m' (by omega) (by omega)

end

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem isDig_eq (c : Char) : isDig c = c.isDigit := by
  unfold isDig Char.isDigit
  rfl

/-- The characters of an AS number. -/
def dg (a : Nat) : List Char := (toString a).toList

theorem dg_eq (a : Nat) : dg a = Nat.toDigits 10 a := by
  simp [dg]

theorem dg_ne (a : Nat) : dg a ≠ [] := by rw [dg_eq]; exact Nat.toDigits_ne_nil

theorem dg_dig {a : Nat} {c : Char} (h : c ∈ dg a) : isDig c = true := by
  rw [dg_eq] at h
  rw [isDig_eq]; exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem render_single (xs : List Nat) :
    (AsPath.render (xs.map AsSet.single).toArray).toList = List.intercalate [' '] (xs.map dg) := by
  unfold AsPath.render
  rw [String.toList_intercalate]
  simp only [List.map_toArray, List.toList_toArray, List.map_map]
  congr 1

theorem intercalate_split (pre : List Nat) (base : List Nat) (hb : base ≠ []) :
    List.intercalate [' '] ((pre ++ base).map dg) =
      (pre.map fun a => dg a ++ [' ']).flatten ++ List.intercalate [' '] (base.map dg) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.append_assoc]
    rw [List.intercalate_cons_of_ne_nil (by simp [hb]), ih]
    simp

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## The network ASes in front: tokens starting with `4`, each followed by a space -/

def piOf (T : List (List Char)) : List Char := (T.map fun t => t ++ [' ']).flatten

theorem piOf_cons (t : List Char) (T : List (List Char)) : piOf (t :: T) = t ++ ' ' :: piOf T := by
  simp [piOf]

structure TokOk (t : List Char) : Prop where
  ne : t ≠ []
  dig : ∀ c ∈ t, isDig c = true

theorem tok_get {t : List Char} (ht : TokOk t) {k : Nat} {c : Char} (h : t[k]? = some c) :
    isDig c = true := ht.dig c (List.mem_of_getElem? h)

theorem tok_ne_sp {t : List Char} (ht : TokOk t) {k : Nat} (h : t[k]? = some ' ') : False := by
  have := tok_get ht h; simp [isDig] at this

theorem get_cons_app_lt {t r : List Char} {k : Nat} (h : k < t.length) : (t ++ ' ' :: r)[k]? = t[k]? :=
  List.getElem?_append_left h
theorem get_cons_app_eq {t r : List Char} : (t ++ ' ' :: r)[t.length]? = some ' ' := by simp
theorem get_cons_app_gt {t r : List Char} {k : Nat} : (t ++ ' ' :: r)[t.length + 1 + k]? = r[k]? := by
  rw [List.getElem?_append_right (by omega)]
  simp [show t.length + 1 + k - t.length = k + 1 by omega]

theorem piOk_of (T : List (List Char)) (hT : ∀ t ∈ T, TokOk t ∧ t[0]? = some '4') : PiOk (piOf T) := by
  induction T with
  | nil => exact ⟨fun k c h => by simp [piOf] at h, fun h => (h (by simp [piOf])).elim,
      fun q h => by simp [piOf] at h⟩
  | cons t T ih =>
    have ht := (hT t (List.mem_cons_self ..)).1
    have h4 := (hT t (List.mem_cons_self ..)).2
    have ih := ih (fun t' h' => hT t' (List.mem_cons_of_mem _ h'))
    have htl : 0 < t.length := List.length_pos_iff.mpr ht.ne
    rw [piOf_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro k c h
      rcases List.getElem?_eq_some_iff.mp h with ⟨hk, hc⟩
      rcases Nat.lt_or_ge k t.length with e | e
      · rw [get_cons_app_lt e] at h; exact Or.inr (tok_get ht h)
      · rcases Nat.eq_or_lt_of_le e with e2 | e2
        · subst e2; rw [get_cons_app_eq] at h; cases h; exact Or.inl rfl
        · obtain ⟨k', rfl⟩ : ∃ k', k = t.length + 1 + k' := ⟨k - t.length - 1, by omega⟩
          rw [get_cons_app_gt] at h; exact ih.alpha k' c h
    · intro _
      by_cases hT0 : piOf T = []
      · simp [hT0]
      · have := ih.last hT0
        have hl : 0 < (piOf T).length := List.length_pos_iff.mpr hT0
        simp only [List.length_append, List.length_cons]
        rw [show t.length + ((piOf T).length + 1) - 1 = t.length + 1 + ((piOf T).length - 1) by omega,
          get_cons_app_gt]
        exact this
    · intro q hq hs
      simp only [List.length_append, List.length_cons] at hq
      rcases Nat.lt_or_ge q t.length with e | e
      · rw [get_cons_app_lt e]
        rcases hs with rfl | hs
        · exact h4
        · rcases Nat.eq_zero_or_pos q with rfl | hpos
          · exact h4
          · rw [get_cons_app_lt (by omega)] at hs; exact (tok_ne_sp ht hs).elim
      · rcases Nat.eq_or_lt_of_le e with e2 | e2
        · exfalso
          subst e2
          rcases hs with hs | hs
          · omega
          · rw [get_cons_app_lt (by omega)] at hs; exact tok_ne_sp ht hs
        · obtain ⟨q', rfl⟩ : ∃ q', q = t.length + 1 + q' := ⟨q - t.length - 1, by omega⟩
          rw [get_cons_app_gt]
          refine ih.start q' (by omega) ?_
          rcases Nat.eq_zero_or_pos q' with rfl | hpos
          · exact Or.inl rfl
          · rcases hs with hs | hs
            · omega
            · right
              rw [show t.length + 1 + q' - 1 = t.length + 1 + (q' - 1) by omega, get_cons_app_gt] at hs
              exact hs

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem inter_cons (t : List Char) (T : List (List Char)) (h : T ≠ []) :
    List.intercalate [' '] (t :: T) = t ++ ' ' :: List.intercalate [' '] T := by
  rw [List.intercalate_cons_of_ne_nil h]; simp

theorem inter_cons_head (t : List Char) (T : List (List Char)) (ht : t ≠ []) :
    (List.intercalate [' '] (t :: T))[0]? = t[0]? := by
  cases T with
  | nil => simp
  | cons t' T =>
    rw [inter_cons _ _ (by simp)]
    cases t with
    | nil => exact (ht rfl).elim
    | cons c _ => simp

theorem inter_alpha : ∀ (T : List (List Char)), (∀ t ∈ T, TokOk t) → Alpha (List.intercalate [' '] T)
  | [], _ => fun k c h => by simp at h
  | [t], hT => fun k c h => by
    simp only [List.intercalate_singleton] at h
    exact Or.inr (tok_get (hT t (by simp)) h)
  | t :: t' :: T, hT => fun k c h => by
    rw [inter_cons _ _ (by simp)] at h
    have ht := hT t (by simp)
    rcases Nat.lt_or_ge k t.length with e | e
    · rw [get_cons_app_lt e] at h; exact Or.inr (tok_get ht h)
    · rcases Nat.eq_or_lt_of_le e with e2 | e2
      · subst e2; rw [get_cons_app_eq] at h; cases h; exact Or.inl rfl
      · obtain ⟨k', rfl⟩ : ∃ k', k = t.length + 1 + k' := ⟨k - t.length - 1, by omega⟩
        rw [get_cons_app_gt] at h
        exact inter_alpha (t' :: T) (fun x hx => hT x (List.mem_cons_of_mem _ hx)) k' c h

theorem inter_sp : ∀ (T : List (List Char)), (∀ t ∈ T, TokOk t) → ∀ k, (List.intercalate [' '] T)[k]? = some ' ' →
    ∃ c, (List.intercalate [' '] T)[k + 1]? = some c ∧ isDig c = true
  | [], _ => fun k h => by simp at h
  | [t], hT => fun k h => by
    simp only [List.intercalate_singleton] at h ⊢
    exact (tok_ne_sp (hT t (by simp)) h).elim
  | t :: t' :: T, hT => fun k h => by
    rw [inter_cons _ _ (by simp)] at h ⊢
    have ht := hT t (by simp)
    rcases Nat.lt_or_ge k t.length with e | e
    · rw [get_cons_app_lt e] at h; exact (tok_ne_sp ht h).elim
    · rcases Nat.eq_or_lt_of_le e with e2 | e2
      · subst e2
        rw [show t.length + 1 = t.length + 1 + 0 from rfl, get_cons_app_gt, inter_cons_head _ _ (hT t' (by simp)).ne]
        have ht' := hT t' (by simp)
        obtain ⟨c, hc⟩ : ∃ c, t'[0]? = some c := by
          cases t' with
          | nil => exact (ht'.ne rfl).elim
          | cons c _ => exact ⟨c, rfl⟩
        exact ⟨c, hc, tok_get ht' hc⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = t.length + 1 + k' := ⟨k - t.length - 1, by omega⟩
        rw [get_cons_app_gt] at h
        rw [show t.length + 1 + k' + 1 = t.length + 1 + (k' + 1) by omega, get_cons_app_gt]
        exact inter_sp (t' :: T) (fun x hx => hT x (List.mem_cons_of_mem _ hx)) k' h

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem dg_64500 : dg 64500 = ['6', '4', '5', '0', '0'] := by decide

theorem tokOk_dg (a : Nat) : TokOk (dg a) := ⟨dg_ne a, fun _ h => dg_dig h⟩

theorem wOk_of (asns : List Nat) : WOk (List.intercalate [' '] ((64500 :: asns).map dg)) := by
  have hT : ∀ t ∈ (64500 :: asns).map dg, TokOk t := by
    intro t ht; obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht; exact tokOk_dg a
  refine ⟨inter_alpha _ hT, ?_, ?_, inter_sp _ hT⟩
  · cases asns with
    | nil => simp [dg_64500]
    | cons a asns =>
      simp only [List.map_cons]
      rw [inter_cons _ _ (by simp), dg_64500]
      simp
  · cases asns with
    | nil => left; simp [dg_64500]
    | cons a asns =>
      right
      simp only [List.map_cons]
      rw [inter_cons _ _ (by simp), dg_64500]
      simp

/-- The rendering of a path of network ASes `pre` in front of an announced path. -/
theorem render_split (pre asns : List Nat) :
    (AsPath.render ((pre ++ 64500 :: asns).map AsSet.single).toArray).toList =
      piOf (pre.map dg) ++ List.intercalate [' '] ((64500 :: asns).map dg) := by
  rw [render_single, intercalate_split _ _ (by simp)]
  simp [piOf, List.map_map, Function.comp_def]

theorem render_base (asns : List Nat) :
    (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList =
      List.intercalate [' '] ((64500 :: asns).map dg) := render_single _

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem window_token : ∀ (T : List (List Char)), (∀ t ∈ T, TokOk t) → ∀ (q n : Nat), 0 < n →
    StartB (List.intercalate [' '] T) q →
    (∀ m, q ≤ m → m < q + n → ∃ c, (List.intercalate [' '] T)[m]? = some c ∧ isDig c = true) →
    EndB (List.intercalate [' '] T) (q + n) →
    ∃ t ∈ T, t.length = n ∧ ∀ m, m < n → (List.intercalate [' '] T)[q + m]? = t[m]?
  | [], _, q, n, hn, _, hd, _ => by
    obtain ⟨c, hc, _⟩ := hd q (Nat.le_refl _) (by omega); simp at hc
  | [t], hT, q, n, hn, hs, hd, he => by
    simp only [List.intercalate_singleton] at hs hd he ⊢
    have ht := hT t (by simp)
    have hq : q = 0 := by
      rcases hs with h | h
      · exact h
      · rcases Nat.eq_zero_or_pos q with h0 | h0
        · exact h0
        · exact (tok_ne_sp ht h).elim
    subst hq
    have hlen : t.length = n := by
      rcases he with h | h
      · have h1 := List.getElem?_eq_none_iff.mp h
        obtain ⟨c, hc, _⟩ := hd (n - 1) (by omega) (by omega)
        have := getElem?_lt hc; simp at h1; omega
      · exact (tok_ne_sp ht (by simpa using h)).elim
    exact ⟨t, by simp, hlen, fun m _ => by simp⟩
  | t :: t' :: T, hT, q, n, hn, hs, hd, he => by
    rw [inter_cons _ _ (by simp)] at hs hd he ⊢
    have ht := hT t (by simp)
    have htl : 0 < t.length := List.length_pos_iff.mpr ht.ne
    rcases Nat.lt_or_ge q t.length with e | e
    · have hq : q = 0 := by
        rcases hs with h | h
        · exact h
        · rcases Nat.eq_zero_or_pos q with h0 | h0
          · exact h0
          · rw [get_cons_app_lt (by omega)] at h; exact (tok_ne_sp ht h).elim
      subst hq
      rcases Nat.lt_trichotomy n t.length with e2 | e2 | e2
      · exfalso
        rcases he with h | h
        · rw [Nat.zero_add, get_cons_app_lt e2] at h; simp at h; omega
        · rw [Nat.zero_add, get_cons_app_lt e2] at h; exact tok_ne_sp ht h
      · exact ⟨t, by simp, e2.symm, fun m hm => by rw [Nat.zero_add, get_cons_app_lt (by omega)]⟩
      · exfalso
        obtain ⟨c, hc, hdc⟩ := hd t.length (by omega) (by omega)
        rw [get_cons_app_eq] at hc; cases hc; simp [isDig] at hdc
    · rcases Nat.eq_or_lt_of_le e with e2 | e2
      · exfalso
        subst e2
        obtain ⟨c, hc, hdc⟩ := hd t.length (Nat.le_refl _) (by omega)
        rw [get_cons_app_eq] at hc; cases hc; simp [isDig] at hdc
      · obtain ⟨q', rfl⟩ : ∃ q', q = t.length + 1 + q' := ⟨q - t.length - 1, by omega⟩
        have hT' : ∀ x ∈ t' :: T, TokOk x := fun x hx => hT x (List.mem_cons_of_mem _ hx)
        have s1 : StartB (List.intercalate [' '] (t' :: T)) q' := by
          rcases Nat.eq_zero_or_pos q' with h0 | h0
          · exact Or.inl h0
          · rcases hs with h | h
            · omega
            · right
              rw [show t.length + 1 + q' - 1 = t.length + 1 + (q' - 1) by omega, get_cons_app_gt] at h
              exact h
        have s2 : ∀ m, q' ≤ m → m < q' + n → ∃ c, (List.intercalate [' '] (t' :: T))[m]? = some c ∧ isDig c = true := by
          intro m a b
          have := hd (t.length + 1 + m) (by omega) (by omega)
          rwa [get_cons_app_gt] at this
        have s3 : EndB (List.intercalate [' '] (t' :: T)) (q' + n) := by
          rw [show t.length + 1 + q' + n = t.length + 1 + (q' + n) by omega] at he
          rcases he with h | h <;> rw [get_cons_app_gt] at h
          · exact Or.inl h
          · exact Or.inr h
        obtain ⟨u, hu, h1, h2⟩ := window_token (t' :: T) hT' q' n hn s1 s2 s3
        refine ⟨u, List.mem_cons_of_mem _ hu, h1, fun m hm => ?_⟩
        rw [show t.length + 1 + q' + m = t.length + 1 + (q' + m) by omega, get_cons_app_gt]
        exact h2 m hm

theorem take2_toDigits : ∀ (k a : Nat), (Nat.toDigits 10 a).length = k + 2 →
    (Nat.toDigits 10 a).take 2 = Nat.toDigits 10 (a / 10 ^ k)
  | 0, a, h => by simp [List.take_of_length_le (by omega : (Nat.toDigits 10 a).length ≤ 2)]
  | k + 1, a, h => by
    have ha : 10 ≤ a := by
      rcases Nat.lt_or_ge a 10 with e | e
      · rw [Nat.toDigits_of_lt_base e] at h; simp at h
      · exact e
    rw [Nat.toDigits_eq_ite (by decide), if_neg (by omega)] at h ⊢
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [List.take_append_of_le_length (by omega), take2_toDigits k (a / 10) (by omega), Nat.div_div_eq_div_mul,
      Nat.pow_succ, Nat.mul_comm]

theorem toDigits_42 : ∀ m, m < 100 → Nat.toDigits 10 m = ['4', '2'] → m = 42 := by
  decide

theorem ge_of_42 {a : Nat} {ds : List Char} (h : dg a = '4' :: '2' :: ds) (hl : ds.length = 8) :
    4200000000 ≤ a := by
  rw [dg_eq] at h
  have h1 := take2_toDigits 8 a (by rw [h]; simp [hl])
  rw [h] at h1
  simp only [List.take_succ_cons, List.take_zero] at h1
  have hlt : a / 10 ^ 8 < 100 := by
    have := (Nat.length_toDigits_le_iff (b := 10) (n := a / 10 ^ 8) (k := 2) (by decide) (by decide)).mp
      (by rw [← h1]; simp)
    simpa using this
  have := toDigits_42 _ hlt h1.symm
  omega

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

theorem RI_false (asns : List Nat) (h : ∀ a ∈ asns, a < 4200000000) :
    RI.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = false := by
  rw [Bool.eq_false_iff]
  intro hf
  have hw := wOk_of asns
  have ha : Alpha (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList := by
    rw [render_base]; exact hw.alpha
  obtain ⟨q, hs, hl, hd, he⟩ := find_RI ha hf
  rw [render_base] at hs hl hd he
  have hT : ∀ t ∈ (64500 :: asns).map dg, TokOk t := by
    intro t ht; obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht; exact tokOk_dg a
  simp only [litAt_cons] at hl
  obtain ⟨t, ht, hlen, hget⟩ := window_token _ hT q 10 (by omega) hs (fun m a b => by
    rcases Nat.lt_or_ge m (q + 2) with e | e
    · rcases Nat.eq_or_lt_of_le a with e2 | e2
      · subst e2; exact ⟨_, hl.1, by decide⟩
      · rw [show m = q + 1 by omega]; exact ⟨_, hl.2.1, by decide⟩
    · exact hd m e b) he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
  have h0 := hget 0 (by omega)
  have h1 := hget 1 (by omega)
  rw [Nat.add_zero, hl.1] at h0
  rw [hl.2.1] at h1
  obtain ⟨ds, hds⟩ : ∃ ds, dg a = '4' :: '2' :: ds := by
    match e : dg a, h0, h1 with
    | c0 :: c1 :: ds, h0, h1 => simp at h0 h1; subst h0; subst h1; exact ⟨ds, rfl⟩
    | [c0], _, h1 => simp at h1
    | [], h0, _ => simp at h0
  have hl8 : ds.length = 8 := by rw [hds] at hlen; simpa using hlen
  have := ge_of_42 hds hl8
  rcases List.mem_cons.mp ha with rfl | ha
  · omega
  · have := h a ha; omega

end Trial.Rx

namespace Trial.Rx

open LeanBatfish

/-! ## Completeness of a few regexes of the configurations -/

theorem bnd_start {l : List Char} (ha : Alpha l) {q : Nat} (hs : StartB l q) (hq : q ≤ l.length) :
    ∃ i, i ≤ l.length ∧ q ∈ Regex.ends l.toArray bnd i := by
  rcases hs with rfl | hs
  · exact ⟨0, by omega, (mem_bnd ha).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exact ⟨0, by omega, (mem_bnd ha).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨q - 1, by omega, (mem_bnd ha).mpr (Or.inl ⟨hs, by omega⟩)⟩

theorem bnd_end {l : List Char} (ha : Alpha l) {k : Nat} (he : EndB l k) (hk : k ≤ l.length) :
    ∃ j, j ∈ Regex.ends l.toArray bnd k := by
  rcases he with h | h
  · have := List.getElem?_eq_none_iff.mp h
    exact ⟨k, (mem_bnd ha).mpr (Or.inr (Or.inr ⟨by omega, rfl⟩))⟩
  · exact ⟨k + 1, (mem_bnd ha).mpr (Or.inl ⟨h, rfl⟩)⟩

theorem find_of {str : String} {R : Regex} (h : ∃ i, i ≤ str.toList.length ∧ ∃ j, j ∈ Regex.ends str.toList.toArray R i) :
    R.find str = true := find_iff.mpr h

theorem R1b_of {str : String} (ha : Alpha str.toList) {q : Nat} (hs : StartB str.toList q)
    (hl : LitAt str.toList q "64500 ".toList) (h1 : LitAt str.toList (q + 6) "174".toList)
    (he : EndB str.toList (q + 9)) : R1b.find str = true := by
  apply find_of
  generalize str.toList = l at ha hs hl h1 he ⊢
  have hlen := litAt_len h1 (by simp)
  simp only [str_174, List.length_cons, List.length_nil] at hlen
  obtain ⟨i, hi, hb⟩ := bnd_start ha hs (by omega)
  obtain ⟨j, hj⟩ := bnd_end ha he (by omega)
  simp only [str_64500s, litAt_cons] at hl
  refine ⟨i, hi, j, ?_⟩
  simp only [R1b, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_64500, str_174, List.length_cons, List.length_nil, chain_nil]
  refine ⟨q, hb, by simp only [litAt_cons]; exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, trivial⟩,
    q + 5 + 1, (mem_bnd ha).mpr (Or.inl ⟨hl.2.2.2.2.2.1, rfl⟩), by simpa using h1, j, by simpa using hj, rfl⟩

theorem R1c_of {str : String} (ha : Alpha str.toList) {q : Nat} (hs : StartB str.toList q)
    (hl : LitAt str.toList q "64500 ".toList) (h1 : LitAt str.toList (q + 6) "3257".toList)
    (he : EndB str.toList (q + 10)) : R1c.find str = true := by
  apply find_of
  generalize str.toList = l at ha hs hl h1 he ⊢
  have hlen := litAt_len h1 (by simp)
  simp only [str_3257, List.length_cons, List.length_nil] at hlen
  obtain ⟨i, hi, hb⟩ := bnd_start ha hs (by omega)
  obtain ⟨j, hj⟩ := bnd_end ha he (by omega)
  simp only [str_64500s, litAt_cons] at hl
  refine ⟨i, hi, j, ?_⟩
  simp only [R1c, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_64500, str_3257, List.length_cons, List.length_nil, chain_nil]
  refine ⟨q, hb, by simp only [litAt_cons]; exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, trivial⟩,
    q + 5 + 1, (mem_bnd ha).mpr (Or.inl ⟨hl.2.2.2.2.2.1, rfl⟩), by simpa using h1, j, by simpa using hj, rfl⟩

theorem R2a_of {str : String} (ha : Alpha str.toList) (h : Pos2 str.toList) : R2a.find str = true := by
  apply find_of
  generalize str.toList = l at ha h ⊢
  obtain ⟨p, h1, h2, h3⟩ := h
  have hfin := fun i j => @mem_ends_finish l.toArray i j (alpha_noLT ha)
  simp only [List.size_toArray] at hfin
  refine ⟨p, by omega, l.length, ?_⟩
  simp only [R2a, mem_sq, List.cons_append, List.nil_append, chain_cons, chain_digs, mem_rep_digit,
    hfin, chain_nil]
  exact ⟨p + 1, (mem_bnd ha).mpr (Or.inl ⟨h1, rfl⟩), fun k a b => h3 k (by omega) (by omega),
    l.length, ⟨by omega, fun k a b => h3 k (by omega) b⟩, l.length, ⟨rfl, rfl⟩, rfl⟩

theorem R3a_of {str : String} (ha : Alpha str.toList) {p : Nat} (h1 : str.toList[p]? = some ' ')
    (h2 : LitAt str.toList (p + 1) "2914 6939".toList) (h3 : EndB str.toList (p + 10)) : R3a.find str = true := by
  apply find_of
  generalize str.toList = l at ha h1 h2 h3 ⊢
  have hlen := litAt_len h2 (by simp)
  simp only [str_2914, List.length_cons, List.length_nil] at hlen
  obtain ⟨j, hj⟩ := bnd_end ha h3 (by omega)
  simp only [str_2914, litAt_cons] at h2
  refine ⟨p, by omega, j, ?_⟩
  simp only [R3a, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_2914', str_6939', List.length_cons, List.length_nil, chain_nil]
  refine ⟨p + 1, (mem_bnd ha).mpr (Or.inl ⟨h1, rfl⟩), ?_, p + 1 + 4 + 1, (mem_bnd ha).mpr (Or.inl ⟨?_, rfl⟩), ?_, j, ?_, rfl⟩
  · simp only [litAt_cons]; exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, trivial⟩
  · simpa [Nat.add_assoc] using h2.2.2.2.2.1
  · simp only [litAt_cons]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.2.2.1
  · simpa [Nat.add_assoc] using hj

theorem R3b_of {str : String} (ha : Alpha str.toList) {p : Nat} (h1 : str.toList[p]? = some ' ')
    (h2 : LitAt str.toList (p + 1) "6939 2914".toList) (h3 : EndB str.toList (p + 10)) : R3b.find str = true := by
  apply find_of
  generalize str.toList = l at ha h1 h2 h3 ⊢
  have hlen := litAt_len h2 (by simp)
  simp only [str_6939, List.length_cons, List.length_nil] at hlen
  obtain ⟨j, hj⟩ := bnd_end ha h3 (by omega)
  simp only [str_6939, litAt_cons] at h2
  refine ⟨p, by omega, j, ?_⟩
  simp only [R3b, mem_sq, List.cons_append, List.nil_append, List.append_assoc, chain_cons, lit_eq,
    chain_lit, str_2914', str_6939', List.length_cons, List.length_nil, chain_nil]
  refine ⟨p + 1, (mem_bnd ha).mpr (Or.inl ⟨h1, rfl⟩), ?_, p + 1 + 4 + 1, (mem_bnd ha).mpr (Or.inl ⟨?_, rfl⟩), ?_, j, ?_, rfl⟩
  · simp only [litAt_cons]; exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, trivial⟩
  · simpa [Nat.add_assoc] using h2.2.2.2.2.1
  · simp only [litAt_cons]
    refine ⟨?_, ?_, ?_, ?_, trivial⟩
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.2.1
    · simpa [Nat.add_assoc] using h2.2.2.2.2.2.2.2.2.1
  · simpa [Nat.add_assoc] using hj

theorem dot_dig {c : Char} (h : isDig c = true) : CharClass.dot.contains c = true := by
  simp only [isDig, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : decide (c ≤ '\n') = false := decide_eq_false (fun h => absurd (Char.le_trans h1 h) (by decide))
  have e2 : decide (c ≤ '\r') = false := decide_eq_false (fun h => absurd (Char.le_trans h1 h) (by decide))
  have e3 : decide ('\u0085' ≤ c) = false := decide_eq_false (fun h => absurd (Char.le_trans h h2) (by decide))
  have e4 : decide ('\u2028' ≤ c) = false := decide_eq_false (fun h => absurd (Char.le_trans h h2) (by decide))
  unfold CharClass.contains CharClass.dot
  simp [e1, e2, e3, e4]

theorem R4a_of {str : String} (ha : Alpha str.toList) (h : Pos4 str.toList) : R4a.find str = true := by
  apply find_of
  generalize str.toList = l at ha h ⊢
  obtain ⟨p, h1, c, h2, h3⟩ := h
  simp only [str_s7018s, litAt_cons] at h1
  have hlt := getElem?_lt h2
  refine ⟨p, by omega, p + 1 + 5 + 1, ?_⟩
  simp only [R4a, mem_sq, List.cons_append, List.nil_append, chain_cons, lit_eq, chain_lit,
    str_7018s, List.length_cons, List.length_nil, mem_ends_chars, List.size_toArray, chain_nil]
  refine ⟨p + 1, (mem_bnd ha).mpr (Or.inl ⟨h1.1, rfl⟩), ?_, p + 1 + 5 + 1, ⟨by omega, ?_, rfl⟩, rfl⟩
  · simp only [litAt_cons]; exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, trivial⟩
  · have : l[p + 1 + 5] = c := by
      have e : p + 1 + 5 = p + 6 := by omega
      simp only [e]; simpa [show p + 6 < l.length by omega] using h2
    simp only [List.getElem_toArray, this]
    exact dot_dig h3

end Trial.Rx
