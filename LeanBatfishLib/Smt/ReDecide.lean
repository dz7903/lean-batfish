import LeanBatfishLib.Smt.Replay

/-!
# Deciding facts about concrete regexes

Brzozowski derivatives with proofs that they agree with the languages of `Re`. They work on
`Cre`, regexes over character codes (`Cre.ofRe` translates, `lang_ofRe`), so that evaluating
them, also in the kernel, only compares numbers:

* `Cre.accepts r w` decides whether the word `w` is in `r`'s language (`accepts_iff`);
* `Cre.incl a b` decides, soundly, whether `a`'s language is included in `b`'s
  (`incl_sound`). It explores the pairs of derivatives of `a` and `b` and then checks that
  the pairs it found are closed under derivatives and that none of them has `a`'s side
  nullable but not `b`'s (`closed_sound`). The exploration itself is not trusted.

A derivative tests the code only by comparing it with the regex's `points` (the bounds of its
ranges and the first codes of its words), so all characters between two consecutive points
have the same derivative (`deriv_congr`): the closure check looks at one code per interval.
-/

namespace LeanBatfish.Smt

/-- Regexes over character codes: words are lists of codes and ranges bounds on codes. -/
inductive Cre where
  | none
  | all
  | allchar
  | word (w : List Nat)
  | range (lo hi : Nat)
  | concat (a b : Cre)
  | union (a b : Cre)
  | inter (a b : Cre)
  | comp (a : Cre)
  | star (a : Cre)
  deriving DecidableEq, Inhabited, Repr, Lean.ToExpr

namespace Cre

def lang : Cre → RegLan
  | .none => reNone
  | .all => reAll
  | .allchar => reAllChar
  | .word w => fun v => v.map Char.toNat = w
  | .range lo hi => fun v => ∃ c, v = [c] ∧ lo ≤ c.toNat ∧ c.toNat ≤ hi
  | .concat a b => reConcat a.lang b.lang
  | .union a b => reUnion a.lang b.lang
  | .inter a b => reInter a.lang b.lang
  | .comp a => reComp a.lang
  | .star a => reStar a.lang

/-! ## From regexes -/

theorem map_toNat_inj : ∀ {v w : List Char}, v.map Char.toNat = w.map Char.toNat ↔ v = w
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: v, b :: w => by
    simp only [List.map_cons, List.cons.injEq, Char.toNat_inj, map_toNat_inj]

/-- The codes of a single character string. -/
def single (s : String) : Option Nat :=
  match s.toList with
  | [a] => some a.toNat
  | _ => Option.none

def ofRe : Re → Cre
  | .none => .none
  | .all => .all
  | .allchar => .allchar
  | .str s => .word (s.toList.map Char.toNat)
  | .range lo hi =>
    match single lo, single hi with
    | some a, some b => .range a b
    | _, _ => .none
  | .concat a b => .concat (ofRe a) (ofRe b)
  | .union a b => .union (ofRe a) (ofRe b)
  | .inter a b => .inter (ofRe a) (ofRe b)
  | .comp a => .comp (ofRe a)
  | .star a => .star (ofRe a)

theorem single_eq_some {s : String} {n : Nat} :
    single s = some n ↔ ∃ a, s.toList = [a] ∧ a.toNat = n := by
  unfold single
  split
  · rename_i a h; simp [h]
  · rename_i h; simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro a ha; exact absurd ha (h a)

theorem lang_range (lo hi : String) : (ofRe (.range lo hi)).lang = reRange lo hi := by
  funext v
  simp only [ofRe, reRange]
  rcases hl : single lo with _ | a <;> rcases hh : single hi with _ | b
  all_goals simp only [lang, reNone, eq_iff_iff, false_iff, not_exists, not_and]
  · intro a b c ha
    have := single_eq_some.mpr ⟨a, ha, rfl⟩; rw [hl] at this; cases this
  · intro a b c ha
    have := single_eq_some.mpr ⟨a, ha, rfl⟩; rw [hl] at this; cases this
  · intro a' b' c _ hb
    have := single_eq_some.mpr ⟨b', hb, rfl⟩; rw [hh] at this; cases this
  · obtain ⟨a', ha, rfl⟩ := single_eq_some.mp hl
    obtain ⟨b', hb, rfl⟩ := single_eq_some.mp hh
    simp only [ha, hb, List.cons.injEq, and_true]
    constructor
    · rintro ⟨c, rfl, h1, h2⟩; exact ⟨a', b', c, rfl, rfl, rfl, h1, h2⟩
    · rintro ⟨a'', b'', c, rfl, rfl, rfl, h1, h2⟩; exact ⟨c, rfl, h1, h2⟩

theorem lang_ofRe : ∀ r : Re, (ofRe r).lang = r.lang
  | .none | .all | .allchar => rfl
  | .str s => by
    funext v; simp only [ofRe, lang, Re.lang, reStr, map_toNat_inj]
  | .range lo hi => lang_range lo hi
  | .concat a b => by simp only [ofRe, lang, Re.lang, lang_ofRe a, lang_ofRe b]
  | .union a b => by simp only [ofRe, lang, Re.lang, lang_ofRe a, lang_ofRe b]
  | .inter a b => by simp only [ofRe, lang, Re.lang, lang_ofRe a, lang_ofRe b]
  | .comp a => by simp only [ofRe, lang, Re.lang, lang_ofRe a]
  | .star a => by simp only [ofRe, lang, Re.lang, lang_ofRe a]

/-! ## Nullability -/

/-- Whether the empty word is in the language. -/
def nullable : Cre → Bool
  | .none => false
  | .all => true
  | .allchar => false
  | .word w => w.isEmpty
  | .range _ _ => false
  | .concat a b => a.nullable && b.nullable
  | .union a b => a.nullable || b.nullable
  | .inter a b => a.nullable && b.nullable
  | .comp a => !a.nullable
  | .star _ => true

theorem nullable_iff : ∀ r : Cre, r.nullable = true ↔ r.lang []
  | .none => by simp [nullable, lang, reNone]
  | .all => by simp [nullable, lang, reAll]
  | .allchar => by simp [nullable, lang, reAllChar]
  | .word w => by simp only [nullable, lang, List.isEmpty_iff, List.map_nil]; exact eq_comm
  | .range lo hi => by simp [nullable, lang]
  | .concat a b => by
    simp only [nullable, Bool.and_eq_true, nullable_iff a, nullable_iff b, lang, reConcat]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨[], [], rfl, ha, hb⟩
    · rintro ⟨u, v, h, ha, hb⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
      exact ⟨ha, hb⟩
  | .union a b => by simp [nullable, nullable_iff a, nullable_iff b, lang, reUnion]
  | .inter a b => by simp [nullable, nullable_iff a, nullable_iff b, lang, reInter]
  | .comp a => by simp [nullable, ← nullable_iff a, lang, reComp]
  | .star a => by simpa [nullable, lang, reStar] using Star.nil

/-! ## Smart constructors

They keep derivatives in a normal form (concatenations nested to the right, unions as sorted
lists without duplicates), so that a regex has finitely many derivatives up to that form. -/

theorem lang_eps : (Cre.word []).lang = reStr "" := by
  funext v; simp [lang, reStr]

theorem reConcat_none_left (b : RegLan) : reConcat reNone b = reNone := by
  funext w; simp [reConcat, reNone]

theorem reConcat_none_right (a : RegLan) : reConcat a reNone = reNone := by
  funext w; simp [reConcat, reNone]

def mkConcat : Cre → Cre → Cre
  | .concat x y, b => mkConcat x (mkConcat y b)
  | a, b =>
    if a == .none || b == .none then .none
    else if a == .word [] then b
    else if b == .word [] then a
    else .concat a b

private theorem mkConcat_base (a b : Cre) :
    (if a == .none || b == .none then Cre.none
      else if a == .word [] then b else if b == .word [] then a else .concat a b).lang =
    reConcat a.lang b.lang := by
  by_cases ha : a = .none
  · subst ha; simp [lang, reConcat_none_left]
  by_cases hb : b = .none
  · subst hb; simp [lang, reConcat_none_right]
  have ha' : (a == Cre.none) = false := by simpa using ha
  have hb' : (b == Cre.none) = false := by simpa using hb
  simp only [ha', hb', Bool.or_self, Bool.false_eq_true, ite_false]
  by_cases ea : a = .word []
  · subst ea; simp only [beq_self_eq_true, ite_true, lang_eps, reConcat_empty_left]
  by_cases eb : b = .word []
  · subst eb
    simp only [beq_iff_eq, ea, ite_false, ite_true, lang_eps, reConcat_empty_right]
  simp only [beq_iff_eq, ea, eb, ite_false, lang]

theorem lang_mkConcat : ∀ a b : Cre, (mkConcat a b).lang = reConcat a.lang b.lang
  | .concat x y, b => by
    rw [mkConcat, lang_mkConcat x, lang_mkConcat y, lang, reConcat_assoc]
  | .none, b => mkConcat_base _ b
  | .all, b => mkConcat_base _ b
  | .allchar, b => mkConcat_base _ b
  | .word w, b => mkConcat_base _ b
  | .range lo hi, b => mkConcat_base _ b
  | .union x y, b => mkConcat_base _ b
  | .inter x y, b => mkConcat_base _ b
  | .comp x, b => mkConcat_base _ b
  | .star x, b => mkConcat_base _ b

/-- The members of a union, without `re.none`. -/
def flatUnion : Cre → List Cre
  | .union a b => flatUnion a ++ flatUnion b
  | .none => []
  | r => [r]

/-- Lexicographic order on lists of codes. -/
def cmpCodes : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpCodes as bs
    | o => o

/-- The constructor of a regex, as a number. -/
def tag : Cre → Nat
  | .none => 0 | .all => 1 | .allchar => 2 | .word _ => 3 | .range _ _ => 4
  | .concat _ _ => 5 | .union _ _ => 6 | .inter _ _ => 7 | .comp _ => 8 | .star _ => 9

/-- An order on regexes, to sort unions. -/
def cmp : Cre → Cre → Ordering
  | .word v, .word w => cmpCodes v w
  | .range a b, .range c d => (compare a c).then (compare b d)
  | .concat a b, .concat c d => (cmp a c).then (cmp b d)
  | .union a b, .union c d => (cmp a c).then (cmp b d)
  | .inter a b, .inter c d => (cmp a c).then (cmp b d)
  | .comp a, .comp b => cmp a b
  | .star a, .star b => cmp a b
  | a, b => compare a.tag b.tag

/-- Insert into a list sorted by `cmp`, without duplicates. -/
def insertSorted (r : Cre) : List Cre → List Cre
  | [] => [r]
  | x :: xs =>
    if r == x then x :: xs
    else if cmp r x == .lt then r :: x :: xs
    else x :: insertSorted r xs

/-- The union of a list of regexes. -/
def unionOf : List Cre → Cre
  | [] => .none
  | [r] => r
  | r :: rs => .union r (unionOf rs)

def mkUnion (a b : Cre) : Cre :=
  unionOf ((flatUnion a ++ flatUnion b).foldr insertSorted [])

theorem lang_unionOf : ∀ (l : List Cre) (w : List Char), (unionOf l).lang w ↔ ∃ r ∈ l, r.lang w
  | [], w => by simp [unionOf, lang, reNone]
  | [r], w => by simp [unionOf]
  | r :: s :: rs, w => by
    show reUnion r.lang (unionOf (s :: rs)).lang w ↔ _
    simp only [reUnion, lang_unionOf (s :: rs) w, List.mem_cons, exists_eq_or_imp]

theorem lang_flatUnion : ∀ (r : Cre) (w : List Char), (∃ x ∈ flatUnion r, x.lang w) ↔ r.lang w
  | .union a b, w => by
    simp only [flatUnion, List.mem_append, lang, reUnion]
    rw [← lang_flatUnion a w, ← lang_flatUnion b w]
    constructor
    · rintro ⟨x, hx | hx, h⟩
      · exact .inl ⟨x, hx, h⟩
      · exact .inr ⟨x, hx, h⟩
    · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
      · exact ⟨x, .inl hx, h⟩
      · exact ⟨x, .inr hx, h⟩
  | .none, w => by simp [flatUnion, lang, reNone]
  | .all, w => by simp [flatUnion]
  | .allchar, w => by simp [flatUnion]
  | .word _, w => by simp [flatUnion]
  | .range _ _, w => by simp [flatUnion]
  | .concat _ _, w => by simp [flatUnion]
  | .inter _ _, w => by simp [flatUnion]
  | .comp _, w => by simp [flatUnion]
  | .star _, w => by simp [flatUnion]

theorem mem_insertSorted (r x : Cre) : ∀ l : List Cre, x ∈ insertSorted r l ↔ x = r ∨ x ∈ l
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    by_cases h : r = y
    · subst h; simp
    · simp only [beq_iff_eq, h, ite_false]
      split
      · simp
      · simp only [List.mem_cons, mem_insertSorted r x ys]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem mem_foldr_insertSorted (x : Cre) :
    ∀ l : List Cre, x ∈ l.foldr insertSorted [] ↔ x ∈ l
  | [] => by simp
  | y :: ys => by
    simp only [List.foldr_cons, mem_insertSorted, mem_foldr_insertSorted x ys, List.mem_cons]

theorem lang_mkUnion (a b : Cre) : (mkUnion a b).lang = reUnion a.lang b.lang := by
  funext w
  simp only [mkUnion, eq_iff_iff, lang_unionOf, mem_foldr_insertSorted, reUnion]
  rw [← lang_flatUnion a w, ← lang_flatUnion b w]
  simp only [List.mem_append]
  constructor
  · rintro ⟨x, hx | hx, h⟩
    · exact .inl ⟨x, hx, h⟩
    · exact .inr ⟨x, hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, .inl hx, h⟩
    · exact ⟨x, .inr hx, h⟩

def mkInter (a b : Cre) : Cre :=
  if a == .none || b == .none then .none else if a == b then a else .inter a b

theorem lang_mkInter (a b : Cre) : (mkInter a b).lang = reInter a.lang b.lang := by
  funext w
  unfold mkInter
  by_cases ha : a = .none
  · subst ha; simp [lang, reInter, reNone]
  by_cases hb : b = .none
  · subst hb; simp [lang, reInter, reNone]
  by_cases hab : a = b
  · subst hab; simp [ha, reInter]
  · simp [ha, hb, hab, lang]

def mkComp : Cre → Cre
  | .comp a => a
  | a => .comp a

theorem lang_mkComp (a : Cre) : (mkComp a).lang = reComp a.lang := by
  cases a <;> try rfl
  funext w; simp [mkComp, lang, reComp]

/-! ## Derivatives -/

/-- The code `n` is in `[lo, hi]`, tested by comparisons with `lo` and `hi + 1`. -/
def inRange (lo hi n : Nat) : Bool := decide (lo ≤ n) && !decide (hi + 1 ≤ n)

theorem inRange_iff (lo hi n : Nat) : inRange lo hi n = true ↔ lo ≤ n ∧ n ≤ hi := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_le]
  omega

/-- The derivative of a regex with respect to the character of code `n`. -/
def deriv (n : Nat) : Cre → Cre
  | .none => .none
  | .all => .all
  | .allchar => .word []
  | .word [] => .none
  | .word (c :: w) => if inRange c c n then .word w else .none
  | .range lo hi => if inRange lo hi n then .word [] else .none
  | .concat a b =>
    if a.nullable then mkUnion (mkConcat (deriv n a) b) (deriv n b)
    else mkConcat (deriv n a) b
  | .union a b => mkUnion (deriv n a) (deriv n b)
  | .inter a b => mkInter (deriv n a) (deriv n b)
  | .comp a => mkComp (deriv n a)
  | .star a => mkConcat (deriv n a) (.star a)

theorem star_cons_iff {A : RegLan} {c : Char} {w : List Char} :
    Star A (c :: w) ↔ ∃ u v, w = u ++ v ∧ A (c :: u) ∧ Star A v := by
  constructor
  · intro h
    generalize hx : c :: w = x at h
    induction h generalizing w with
    | nil => cases hx
    | @cons u v hu hv ih =>
      cases u with
      | nil => exact ih hx
      | cons d u =>
        simp only [List.cons_append, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨u, v, rfl, hu, hv⟩
  · rintro ⟨u, v, rfl, hu, hv⟩
    exact Star.cons (u := c :: u) hu hv

theorem concat_cons_iff {A B : RegLan} {c : Char} {w : List Char} :
    reConcat A B (c :: w) ↔ (∃ u v, w = u ++ v ∧ A (c :: u) ∧ B v) ∨ (A [] ∧ B (c :: w)) := by
  simp only [reConcat]
  constructor
  · rintro ⟨u, v, h, hu, hv⟩
    cases u with
    | nil => simp only [List.nil_append] at h; subst h; exact .inr ⟨hu, hv⟩
    | cons d u =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨u, v, rfl, hu, hv⟩
  · rintro (⟨u, v, rfl, hu, hv⟩ | ⟨hu, hv⟩)
    · exact ⟨c :: u, v, rfl, hu, hv⟩
    · exact ⟨[], c :: w, rfl, hu, hv⟩

theorem lang_deriv (c : Char) : ∀ (r : Cre) (w : List Char),
    (deriv c.toNat r).lang w ↔ r.lang (c :: w)
  | .none, w => by simp [deriv, lang, reNone]
  | .all, w => by simp [deriv, lang, reAll]
  | .allchar, w => by simp [deriv, lang, reAllChar]
  | .word [], w => by simp [deriv, lang, reNone]
  | .word (d :: v), w => by
    simp only [deriv, lang, List.map_cons, List.cons.injEq]
    by_cases h : inRange d d c.toNat = true
    · have : c.toNat = d := by have := (inRange_iff _ _ _).mp h; omega
      rw [ite_eq_left h]; simp [lang, this]
    · have : ¬ c.toNat = d := fun e => h ((inRange_iff _ _ _).mpr (by omega))
      rw [ite_eq_right h]; simp [lang, reNone, this]
  | .range lo hi, w => by
    simp only [deriv, lang]
    by_cases h : inRange lo hi c.toNat = true
    · have := (inRange_iff _ _ _).mp h
      simp only [h, ite_true, lang, List.map_eq_nil_iff, List.cons.injEq]
      constructor
      · rintro rfl; exact ⟨c, ⟨rfl, rfl⟩, this⟩
      · rintro ⟨d, ⟨rfl, rfl⟩, _⟩; rfl
    · simp only [h, Bool.false_eq_true, ite_false, lang, reNone, false_iff, not_exists,
        not_and, List.cons.injEq]
      rintro d ⟨rfl, rfl⟩ h1 h2
      exact h ((inRange_iff _ _ _).mpr ⟨h1, h2⟩)
  | .concat a b, w => by
    simp only [deriv, lang]
    rw [concat_cons_iff, ← nullable_iff]
    by_cases hn : a.nullable = true
    · simp only [hn, ite_true, lang_mkUnion, lang_mkConcat, reUnion, true_and]
      rw [lang_deriv c b w]
      simp only [reConcat, lang_deriv c a]
    · simp only [hn, Bool.false_eq_true, ite_false, lang_mkConcat, false_and, or_false]
      simp only [reConcat, lang_deriv c a]
  | .union a b, w => by
    simp only [deriv, lang, lang_mkUnion, reUnion, lang_deriv c a w, lang_deriv c b w]
  | .inter a b, w => by
    simp only [deriv, lang, lang_mkInter, reInter, lang_deriv c a w, lang_deriv c b w]
  | .comp a, w => by
    simp only [deriv, lang, lang_mkComp, reComp, lang_deriv c a w]
  | .star a, w => by
    simp only [deriv, lang, lang_mkConcat, reStar]
    rw [star_cons_iff]
    simp only [reConcat, lang_deriv c a]

/-! ## Matching a word -/

/-- Whether the word of codes `w` is in `r`'s language, by derivatives. -/
def accepts (r : Cre) : List Nat → Bool
  | [] => r.nullable
  | c :: w => accepts (deriv c r) w

theorem accepts_iff : ∀ (r : Cre) (w : List Char), r.accepts (w.map Char.toNat) = true ↔ r.lang w
  | r, [] => nullable_iff r
  | r, c :: w => by rw [List.map_cons, accepts, accepts_iff, lang_deriv]

/-! ## Character classes -/

/-- The codes where the tests of `r`'s derivatives change value. -/
def points : Cre → List Nat
  | .word (c :: _) => [c, c + 1]
  | .range lo hi => [lo, hi + 1]
  | .concat a b | .union a b | .inter a b => a.points ++ b.points
  | .comp a | .star a => a.points
  | _ => []

theorem inRange_congr {lo hi n m : Nat} (h1 : lo ≤ n ↔ lo ≤ m) (h2 : hi + 1 ≤ n ↔ hi + 1 ≤ m) :
    inRange lo hi n = inRange lo hi m := by
  simp only [inRange, h1, h2]

/-- Two codes on the same side of each point of `r` have the same derivative. -/
theorem deriv_congr (n m : Nat) :
    ∀ r : Cre, (∀ p ∈ r.points, (p ≤ n ↔ p ≤ m)) → deriv n r = deriv m r
  | .none, _ | .all, _ | .allchar, _ | .word [], _ => rfl
  | .word (c :: w), h => by
    simp only [points] at h
    simp only [deriv, inRange_congr (h c (by simp)) (h (c + 1) (by simp))]
  | .range lo hi, h => by
    simp only [points] at h
    simp only [deriv, inRange_congr (h lo (by simp)) (h (hi + 1) (by simp))]
  | .concat a b, h => by
    simp only [points, List.mem_append] at h
    simp only [deriv, deriv_congr n m a (fun p hp => h p (.inl hp)),
      deriv_congr n m b (fun p hp => h p (.inr hp))]
  | .union a b, h => by
    simp only [points, List.mem_append] at h
    simp only [deriv, deriv_congr n m a (fun p hp => h p (.inl hp)),
      deriv_congr n m b (fun p hp => h p (.inr hp))]
  | .inter a b, h => by
    simp only [points, List.mem_append] at h
    simp only [deriv, deriv_congr n m a (fun p hp => h p (.inl hp)),
      deriv_congr n m b (fun p hp => h p (.inr hp))]
  | .comp a, h => by
    simp only [points] at h
    simp only [deriv, deriv_congr n m a h]
  | .star a, h => by
    simp only [points] at h
    simp only [deriv, deriv_congr n m a h]

/-- The representative of `n` among the points `ps`: the greatest point at most `n`, or 0. -/
def rep (ps : List Nat) (n : Nat) : Nat :=
  ps.foldl (fun m p => if p ≤ n && m < p then p else m) 0

private theorem foldl_rep_mono (n : Nat) : ∀ (ps : List Nat) (k : Nat),
    k ≤ ps.foldl (fun m p => if p ≤ n && m < p then p else m) k
  | [], k => Nat.le_refl _
  | x :: xs, k => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (foldl_rep_mono n xs _)
    split <;> simp_all [Nat.le_of_lt]

private theorem foldl_rep (n : Nat) : ∀ (ps : List Nat) (m : Nat), m ≤ n →
    let r := ps.foldl (fun m p => if p ≤ n && m < p then p else m) m
    r ≤ n ∧ (r = m ∨ r ∈ ps) ∧ ∀ p ∈ ps, p ≤ n → p ≤ r
  | [], m, hm => by simp [hm]
  | q :: ps, m, hm => by
    simp only [List.foldl_cons]
    have hq : (if q ≤ n && m < q then q else m) ≤ n := by split <;> simp_all
    obtain ⟨h1, h2, h3⟩ := foldl_rep n ps _ hq
    refine ⟨h1, ?_, ?_⟩
    · rcases h2 with h2 | h2
      · rw [h2]; split
        · exact .inr (List.mem_cons_self ..)
        · exact .inl rfl
      · exact .inr (List.mem_cons_of_mem _ h2)
    · intro p hp hpn
      rcases List.mem_cons.mp hp with rfl | hp
      · have : p ≤ (if p ≤ n && m < p then p else m) := by
          split
          · exact Nat.le_refl _
          · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and,
              Nat.not_lt] at hc; exact hc hpn
        exact Nat.le_trans this (foldl_rep_mono n ps _)
      · exact h3 p hp hpn

theorem rep_le (ps : List Nat) (n : Nat) : rep ps n ≤ n :=
  (foldl_rep n ps 0 (Nat.zero_le _)).1

theorem rep_mem (ps : List Nat) (n : Nat) : rep ps n ∈ 0 :: ps := by
  rcases (foldl_rep n ps 0 (Nat.zero_le _)).2.1 with h | h
  · exact h ▸ List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ h

theorem le_rep_iff (ps : List Nat) (n : Nat) {p : Nat} (hp : p ∈ ps) : p ≤ n ↔ p ≤ rep ps n :=
  ⟨(foldl_rep n ps 0 (Nat.zero_le _)).2.2 p hp, fun h => Nat.le_trans h (rep_le ps n)⟩

/-! ## Inclusion -/

/-- The pairs of derivatives of `a` and `b`, one per class of characters. -/
def succs (a b : Cre) : List (Cre × Cre) :=
  ((0 :: (a.points ++ b.points)).eraseDups).map fun p => (deriv p a, deriv p b)

/-- Every pair of `S` with a nonempty left side has its derivatives in `S`, and the right
side nullable when the left one is. -/
def closed (S : List (Cre × Cre)) : Bool :=
  S.all fun q => q.1 == .none ||
    ((!q.1.nullable || q.2.nullable) && (succs q.1 q.2).all (S.contains ·))

theorem closed_sound (S : List (Cre × Cre)) (hS : closed S = true) :
    ∀ (w : List Char) (a b : Cre), (a, b) ∈ S → a.lang w → b.lang w := by
  intro w
  induction w with
  | nil =>
    intro a b hab ha
    have h := List.all_eq_true.mp hS _ hab
    by_cases hn : a = .none
    · subst hn; exact absurd ha id
    have h' : (!a.nullable || b.nullable) = true ∧ (succs a b).all (S.contains ·) = true := by
      simpa [hn] using h
    rcases Bool.or_eq_true_iff.mp h'.1 with h1 | h1
    · rw [← nullable_iff] at ha; rw [ha] at h1; cases h1
    · exact (nullable_iff b).mp h1
  | cons c w ih =>
    intro a b hab ha
    have h := List.all_eq_true.mp hS _ hab
    by_cases hn : a = .none
    · subst hn; exact absurd ha id
    have h' : (!a.nullable || b.nullable) = true ∧ (succs a b).all (S.contains ·) = true := by
      simpa [hn] using h
    let m := rep (a.points ++ b.points) c.toNat
    have hda : deriv c.toNat a = deriv m a := deriv_congr _ _ a fun p hp =>
      le_rep_iff _ _ (List.mem_append_left _ hp)
    have hdb : deriv c.toNat b = deriv m b := deriv_congr _ _ b fun p hp =>
      le_rep_iff _ _ (List.mem_append_right _ hp)
    have hmem : (deriv m a, deriv m b) ∈ succs a b :=
      List.mem_map.mpr ⟨m, List.mem_eraseDups.mpr (rep_mem _ _), rfl⟩
    have hin : (deriv m a, deriv m b) ∈ S := by
      have := List.all_eq_true.mp h'.2 _ hmem
      simpa using this
    rw [← lang_deriv, hda] at ha
    rw [← lang_deriv, hdb]
    exact ih _ _ hin ha

/-- Collects the pairs of derivatives reachable from the pairs to do, within `fuel` steps. -/
def explore : Nat → List (Cre × Cre) → List (Cre × Cre) → List (Cre × Cre)
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel + 1, q :: todo, seen =>
    if seen.contains q then explore fuel todo seen
    else if q.1 == .none then explore fuel todo (q :: seen)
    else explore fuel (succs q.1 q.2 ++ todo) (q :: seen)

/-- Whether `a`'s language is included in `b`'s: `false` when it is not, or when the
exploration does not close within its fuel. -/
def incl (a b : Cre) : Bool :=
  let S := explore 100000 [(a, b)] []
  S.contains (a, b) && closed S

theorem incl_sound {a b : Cre} (h : incl a b = true) (w : List Char) (ha : a.lang w) :
    b.lang w := by
  simp only [incl, Bool.and_eq_true, List.contains_iff_mem] at h
  exact closed_sound _ h.2 w a b h.1 ha

/-! ## Inclusion from a certificate

The kernel only checks the closure of a set of pairs found beforehand (by `explore`, run by
the tactic), stored as a search tree ordered by `cmp`, so that looking a pair up takes a few
comparisons. -/

/-- A search tree of pairs of regexes. -/
inductive PTree where
  | leaf
  | node (l : PTree) (k : Cre × Cre) (r : PTree)
  deriving Inhabited, Lean.ToExpr

def cmpPair (p q : Cre × Cre) : Ordering := (cmp p.1 q.1).then (cmp p.2 q.2)

def PTree.toList : PTree → List (Cre × Cre)
  | .leaf => []
  | .node l k r => l.toList ++ k :: r.toList

def PTree.find : PTree → Cre × Cre → Bool
  | .leaf, _ => false
  | .node l k r, x =>
    match cmpPair x k with
    | .lt => l.find x
    | .gt => r.find x
    | .eq => x == k

theorem PTree.find_sound : ∀ {t : PTree} {x : Cre × Cre}, t.find x = true → x ∈ t.toList
  | .leaf, _, h => by simp [find] at h
  | .node l k r, x, h => by
    simp only [find] at h
    simp only [toList, List.mem_append, List.mem_cons]
    split at h
    · exact .inl (find_sound h)
    · exact .inr (.inr (find_sound h))
    · exact .inr (.inl (by simpa using h))

/-- A balanced tree of a list sorted by `cmpPair`. -/
partial def PTree.ofSorted (xs : Array (Cre × Cre)) (lo hi : Nat) : PTree :=
  if lo ≥ hi then .leaf
  else
    let mid := (lo + hi) / 2
    .node (ofSorted xs lo mid) xs[mid]! (ofSorted xs (mid + 1) hi)

/-- `closed`, with the lookups in a search tree. -/
def closedT (T : PTree) : Bool :=
  T.toList.all fun q => q.1 == .none ||
    ((!q.1.nullable || q.2.nullable) && (succs q.1 q.2).all T.find)

theorem closedT_sound (T : PTree) (hS : closedT T = true) :
    ∀ (w : List Char) (a b : Cre), (a, b) ∈ T.toList → a.lang w → b.lang w := by
  intro w
  induction w with
  | nil =>
    intro a b hab ha
    have h := List.all_eq_true.mp hS _ hab
    by_cases hn : a = .none
    · subst hn; exact absurd ha id
    have h' : (!a.nullable || b.nullable) = true ∧ (succs a b).all T.find = true := by
      simpa [hn] using h
    rcases Bool.or_eq_true_iff.mp h'.1 with h1 | h1
    · rw [← nullable_iff] at ha; rw [ha] at h1; cases h1
    · exact (nullable_iff b).mp h1
  | cons c w ih =>
    intro a b hab ha
    have h := List.all_eq_true.mp hS _ hab
    by_cases hn : a = .none
    · subst hn; exact absurd ha id
    have h' : (!a.nullable || b.nullable) = true ∧ (succs a b).all T.find = true := by
      simpa [hn] using h
    let m := rep (a.points ++ b.points) c.toNat
    have hda : deriv c.toNat a = deriv m a := deriv_congr _ _ a fun p hp =>
      le_rep_iff _ _ (List.mem_append_left _ hp)
    have hdb : deriv c.toNat b = deriv m b := deriv_congr _ _ b fun p hp =>
      le_rep_iff _ _ (List.mem_append_right _ hp)
    have hmem : (deriv m a, deriv m b) ∈ succs a b :=
      List.mem_map.mpr ⟨m, List.mem_eraseDups.mpr (rep_mem _ _), rfl⟩
    have hin : (deriv m a, deriv m b) ∈ T.toList :=
      PTree.find_sound (List.all_eq_true.mp h'.2 _ hmem)
    rw [← lang_deriv, hda] at ha
    rw [← lang_deriv, hdb]
    exact ih _ _ hin ha

/-- The certificate for the inclusion of `a`'s language in `b`'s, if `explore` finds one. -/
def inclCert (a b : Cre) : Option PTree :=
  let S := explore 100000 [(a, b)] []
  let sorted := S.toArray.qsort (fun p q => cmpPair p q == .lt)
  let T := PTree.ofSorted sorted 0 sorted.size
  if T.find (a, b) && closedT T then some T else Option.none

/-! ## Consuming a prefix -/

/-- The derivative by a word of codes. -/
def derivs (r : Cre) : List Nat → Cre
  | [] => r
  | c :: w => derivs (deriv c r) w

theorem lang_derivs : ∀ (r : Cre) (w v : List Char),
    (r.derivs (w.map Char.toNat)).lang v ↔ r.lang (w ++ v)
  | r, [], v => Iff.rfl
  | r, c :: w, v => by rw [List.map_cons, derivs, lang_derivs, lang_deriv]; rfl

/-- Whether two regexes have the same language: syntactically equal, or each included in the
other. -/
def equiv (a b : Cre) : Bool := a == b || (incl a b && incl b a)

theorem equiv_sound {a b : Cre} (h : equiv a b = true) : a.lang = b.lang := by
  simp only [equiv, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with rfl | ⟨h1, h2⟩
  · rfl
  · funext w; exact propext ⟨incl_sound h1 w, incl_sound h2 w⟩

end Cre

/-! ## Facts about the languages of regexes -/

namespace Re

theorem inRe_iff_true (r : Re) (s : String)
    (h : (Cre.ofRe r).accepts (s.toList.map Char.toNat) = true) : InRe s r.lang ↔ True :=
  iff_true_intro (by rw [InRe, ← Cre.lang_ofRe, ← Cre.accepts_iff]; exact h)

theorem inRe_iff_false (r : Re) (s : String)
    (h : (Cre.ofRe r).accepts (s.toList.map Char.toNat) = false) : InRe s r.lang ↔ False :=
  iff_false_intro fun hm => by
    rw [InRe, ← Cre.lang_ofRe, ← Cre.accepts_iff, h] at hm; cases hm

/-- `re.inter a (re.comp b)` is empty when a certificate shows that `a`'s language is
included in `b`'s. -/
theorem inter_comp_eq_none_cert {a b : Re} {ca cb : Cre} (T : Cre.PTree)
    (ha : Cre.ofRe a = ca) (hb : Cre.ofRe b = cb)
    (h : (T.find (ca, cb) && Cre.closedT T) = true) :
    reInter a.lang (reComp b.lang) = reNone := by
  funext w
  simp only [Bool.and_eq_true] at h
  simp only [reInter, reComp, reNone, eq_iff_iff, iff_false, not_and, Classical.not_not,
    ← Cre.lang_ofRe, ha, hb]
  exact Cre.closedT_sound T h.2 w ca cb (Cre.PTree.find_sound h.1)

/-- A word with prefix `p` is in `r` when the rest is in `r'`, a regex for the derivative of
`r` by `p`. -/
theorem inRe_consume (p w : String) (r r' : Re)
    (h : Cre.equiv ((Cre.ofRe r).derivs (p.toList.map Char.toNat)) (Cre.ofRe r') = true) :
    InRe (p ++ w) r.lang ↔ InRe w r'.lang := by
  simp only [InRe, String.toList_append, ← Cre.lang_ofRe, ← Cre.equiv_sound h, Cre.lang_derivs]

end Re

/-! ## Reading languages back as regexes -/

open Lean Meta Elab Tactic

/-- The regex whose language is `e`, an expression written with the operations on languages
(definitionally: `Re.lang` of the result unfolds to `e`). -/
partial def reifyLang (e : Expr) : MetaM Expr := do
  let e ← zetaReduce (← instantiateMVars e)
  match e.getAppFnArgs with
  | (``reNone, #[]) => return mkConst ``Re.none
  | (``reAll, #[]) => return mkConst ``Re.all
  | (``reAllChar, #[]) => return mkConst ``Re.allchar
  | (``reStr, #[s]) => return mkApp (mkConst ``Re.str) s
  | (``reRange, #[a, b]) => return mkApp2 (mkConst ``Re.range) a b
  | (``reConcat, #[a, b]) => return mkApp2 (mkConst ``Re.concat) (← reifyLang a) (← reifyLang b)
  | (``reUnion, #[a, b]) => return mkApp2 (mkConst ``Re.union) (← reifyLang a) (← reifyLang b)
  | (``reInter, #[a, b]) => return mkApp2 (mkConst ``Re.inter) (← reifyLang a) (← reifyLang b)
  | (``reComp, #[a]) => return mkApp (mkConst ``Re.comp) (← reifyLang a)
  | (``reStar, #[a]) => return mkApp (mkConst ``Re.star) (← reifyLang a)
  | (``Re.lang, #[r]) => return r
  | _ => throwError "reifyLang: not a regular language: {e}"

/-- The regex value of `e`, an expression written with the operations on languages and string
literals. -/
partial def reifyValue (e : Expr) : MetaM Re := do
  let e ← zetaReduce (← instantiateMVars e)
  let str (s : Expr) : MetaM String := do
    let .lit (.strVal v) := s.consumeMData | throwError "reifyValue: not a string literal: {s}"
    return v
  match e.getAppFnArgs with
  | (``reNone, #[]) => return .none
  | (``reAll, #[]) => return .all
  | (``reAllChar, #[]) => return .allchar
  | (``reStr, #[s]) => return .str (← str s)
  | (``reRange, #[a, b]) => return .range (← str a) (← str b)
  | (``reConcat, #[a, b]) => return .concat (← reifyValue a) (← reifyValue b)
  | (``reUnion, #[a, b]) => return .union (← reifyValue a) (← reifyValue b)
  | (``reInter, #[a, b]) => return .inter (← reifyValue a) (← reifyValue b)
  | (``reComp, #[a]) => return .comp (← reifyValue a)
  | (``reStar, #[a]) => return .star (← reifyValue a)
  | _ => throwError "reifyValue: not a concrete regular language: {e}"

/-- Replaces the let-variables of the context by their values, in the goal and the
hypotheses (replay introduces a step's `let`s as local definitions). -/
elab "zeta_lets" : tactic => withMainContext do
  let mut goal ← getMainGoal
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← zetaReduce (← instantiateMVars decl.type)
    goal ← goal.replaceLocalDeclDefEq decl.fvarId ty
  goal ← goal.replaceTargetDefEq (← zetaReduce (← instantiateMVars (← goal.getType)))
  replaceMainGoal [goal]

/-- Closes `InRe s L ↔ True` or `InRe s L ↔ False` for a constant string `s` and a concrete
language `L`, by matching. -/
elab "re_eval" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← zetaReduce (← instantiateMVars (← goal.getType))
  let some (lhs, rhs) := t.iff? | throwError "re_eval: not an equivalence"
  let (``InRe, #[s, l]) := lhs.getAppFnArgs | throwError "re_eval: not a membership"
  let r ← reifyLang l
  let lemma ← if rhs.isConstOf ``True then pure ``Re.inRe_iff_true
    else if rhs.isConstOf ``False then pure ``Re.inRe_iff_false
    else throwError "re_eval: not a truth value"
  let rs ← Term.exprToSyntax r
  let ss ← Term.exprToSyntax s
  let lemmaId := mkIdent lemma
  evalTactic (← `(tactic| first
    | exact $lemmaId $rs $ss (by decide)
    | exact $lemmaId $rs $ss (by decide +kernel)))

/-- Closes `re.inter a (re.comp b) = re.none` for concrete languages, by the inclusion
check. -/
elab "re_inclusion" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← zetaReduce (← instantiateMVars (← goal.getType))
  let some (_, lhs, _) := t.eq? | throwError "re_inclusion: not an equation"
  let (``reInter, #[a, cb]) := lhs.getAppFnArgs | throwError "re_inclusion: not an intersection"
  let (``reComp, #[b]) := cb.getAppFnArgs | throwError "re_inclusion: not a complement"
  let ra ← Term.exprToSyntax (← reifyLang a)
  let rb ← Term.exprToSyntax (← reifyLang b)
  let ca := Cre.ofRe (← reifyValue a)
  let cb := Cre.ofRe (← reifyValue b)
  let some T := Cre.inclCert ca cb
    | throwError "re_inclusion: no certificate for the inclusion"
  let caS ← Term.exprToSyntax (toExpr ca)
  let cbS ← Term.exprToSyntax (toExpr cb)
  let TS ← Term.exprToSyntax (toExpr T)
  evalTactic (← `(tactic|
    exact Re.inter_comp_eq_none_cert (a := $ra) (b := $rb) (ca := $caS) (cb := $cbS) $TS
      (by decide +kernel) (by decide +kernel) (by decide +kernel)))

end LeanBatfish.Smt
