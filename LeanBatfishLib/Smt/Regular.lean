import LeanBatfishLib.Smt.FindBridge
import LeanBatfishLib.Smt.ReDecide

/-!
# Regular constraints, decided in Lean

The verification conditions of routing policies constrain strings by regexes: the rendering of
a route's AS path is found by the regex of an interface, the decimal string of a router's AS
number is one of a class's values, and what a link delivers, a concatenation of such strings,
must be found by another regex. Each string is constrained on its own, so a condition of this
kind is an inclusion of regular languages, which `Cre.incl` decides with a proof
(`LeanBatfishLib.Smt.ReDecide`). This file states such conditions so that they are checked by
evaluation, with no solver:

* `findCre r` is a regex for the strings `Regex.find r` finds: `find_iff_findCre`, for plain
  strings, from `find_iff_inRe` and `Cre.unmark`, which removes the two markers of the marked
  form (a derivative at each end; the one at the end through `Cre.rev`).
* A *term* is a concatenation of variables and literals (`Piece`); with a regex for each
  variable, `termRe` is a regex for the term, and `entails` checks that it is included in a
  given regex. `entails_sound` concludes about any strings in the variables' languages.

The tactic `regular` (`LeanBatfishLib.Smt.RegularTactic`) reads the hypotheses and the goal as
such constraints.
-/

namespace LeanBatfish.Smt

namespace Cre

/-! ## Reversal -/

/-- The regex of the reversed words. -/
def rev : Cre → Cre
  | .concat a b => .concat (rev b) (rev a)
  | .union a b => .union (rev a) (rev b)
  | .inter a b => .inter (rev a) (rev b)
  | .comp a => .comp (rev a)
  | .star a => .star (rev a)
  | .word w => .word w.reverse
  | .none => .none
  | .all => .all
  | .allchar => .allchar
  | .range lo hi => .range lo hi

theorem Star.single {A : RegLan} {u : List Char} (h : A u) : Star A u := by
  have := Star.cons h Star.nil
  simpa using this

theorem Star.append {A : RegLan} {u v : List Char} (hu : Star A u) (hv : Star A v) :
    Star A (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | @cons x y hx _ ih => rw [List.append_assoc]; exact Star.cons hx ih

theorem star_reverse {A B : RegLan} (h : ∀ w, A w → B w.reverse) :
    ∀ w, Star A w → Star B w.reverse := by
  intro w hw
  induction hw with
  | nil => exact Star.nil
  | @cons u v hu _ ih =>
    rw [List.reverse_append]
    exact Star.append ih (Star.single (h u hu))

theorem lang_rev : ∀ (r : Cre) (w : List Char), (rev r).lang w ↔ r.lang w.reverse
  | .none, w => Iff.rfl
  | .all, w => Iff.rfl
  | .allchar, w => by simp [rev, lang, reAllChar]
  | .word v, w => by
    simp only [rev, lang, List.map_reverse]
    constructor
    · intro h; rw [h, List.reverse_reverse]
    · intro h; rw [← h, List.reverse_reverse]
  | .range lo hi, w => by
    simp only [rev, lang]
    constructor
    · rintro ⟨c, rfl, h⟩; exact ⟨c, rfl, h⟩
    · rintro ⟨c, hc, h⟩
      refine ⟨c, ?_, h⟩
      have := congrArg List.reverse hc
      simpa using this
  | .concat a b, w => by
    simp only [rev, lang, reConcat]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨v.reverse, u.reverse, by simp, (lang_rev a v).mp hv, (lang_rev b u).mp hu⟩
    · rintro ⟨u, v, h, hu, hv⟩
      refine ⟨v.reverse, u.reverse, ?_, (lang_rev b _).mpr (by simpa using hv),
        (lang_rev a _).mpr (by simpa using hu)⟩
      have := congrArg List.reverse h
      simpa using this
  | .union a b, w => by
    simp only [rev, lang, reUnion, lang_rev a, lang_rev b]
  | .inter a b, w => by
    simp only [rev, lang, reInter, lang_rev a, lang_rev b]
  | .comp a, w => by
    simp only [rev, lang, reComp, lang_rev a]
  | .star a, w => by
    simp only [rev, lang, reStar]
    constructor
    · exact star_reverse (fun u hu => (lang_rev a u).mp hu) w
    · intro h
      have := star_reverse (A := a.lang) (B := (rev a).lang)
        (fun u hu => (lang_rev a u.reverse).mpr (by simpa using hu)) w.reverse h
      simpa using this

/-! ## Removing the markers -/

/-- The words `w` such that `"\x02" ++ w ++ "\x03"` is in `r`'s language. -/
def unmark (r : Cre) : Cre := rev (deriv 3 (rev (deriv 2 r)))

theorem lang_unmark (r : Cre) (w : List Char) :
    (unmark r).lang w ↔ r.lang ('\x02' :: (w ++ ['\x03'])) := by
  unfold unmark
  rw [lang_rev, show (3 : Nat) = ('\x03' : Char).toNat from rfl, lang_deriv, lang_rev,
    show (2 : Nat) = ('\x02' : Char).toNat from rfl, lang_deriv]
  simp

end Cre

/-! ## Plain strings -/

/-- The plain characters: all but the two markers and the line terminators. -/
def plainCharCre : Cre :=
  .union (.range 0 1) (.union (.range 4 9) (.union (.range 11 12) (.union (.range 14 132)
    (.union (.range 134 8231) (.range 8234 4294967295)))))

/-- The plain strings. -/
def plainCre : Cre := .star plainCharCre

/-- Whether a code is that of a plain character. -/
def plainCode (n : Nat) : Bool :=
  !(n == 2 || n == 3 || n == 10 || n == 13 || n == 133 || n == 8232 || n == 8233)

theorem plainCode_toNat {c : Char} (h : plainChar c = true) : plainCode c.toNat = true := by
  have hne : ∀ d : Char, c ≠ d → c.toNat ≠ d.toNat := fun d hcd e =>
    hcd (Char.ext (UInt32.toNat_inj.mp e))
  simp only [plainChar, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have e1 := hne _ h1
  have e2 := hne _ h2
  have e3 := hne _ h3
  have e4 := hne _ h4
  have e5 := hne _ h5
  have e6 := hne _ h6
  have e7 := hne _ h7
  have d1 : ('\x02' : Char).toNat = 2 := rfl
  have d2 : ('\x03' : Char).toNat = 3 := rfl
  have d3 : ('\n' : Char).toNat = 10 := rfl
  have d4 : ('\r' : Char).toNat = 13 := rfl
  have d5 : ('\x85' : Char).toNat = 133 := rfl
  have d6 : ('\u2028' : Char).toNat = 8232 := rfl
  have d7 : ('\u2029' : Char).toNat = 8233 := rfl
  rw [d1] at e1; rw [d2] at e2; rw [d3] at e3; rw [d4] at e4; rw [d5] at e5; rw [d6] at e6
  rw [d7] at e7
  simp [plainCode, e1, e2, e3, e4, e5, e6, e7]

theorem plainCharCre_lang {c : Char} (h : plainChar c = true) : plainCharCre.lang [c] := by
  have hp := plainCode_toNat h
  simp only [plainCode, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hp
  have hlt : c.toNat < 4294967296 := c.val.toNat_lt
  simp only [plainCharCre, Cre.lang, reUnion, List.cons.injEq, and_true, exists_eq_left']
  omega

theorem lang_plainCre {s : String} (h : Plain s) : plainCre.lang s.toList := by
  unfold Plain at h
  generalize s.toList = w at h
  show Star plainCharCre.lang w
  induction w with
  | nil => exact Star.nil
  | cons c w ih =>
    have := Star.cons (u := [c]) (plainCharCre_lang (h c (by simp)))
      (ih fun d hd => h d (by simp [hd]))
    simpa using this

/-! ## Dropping what no plain string matches -/

namespace Cre

/-- The regex without the words and the single characters that are not plain: on plain strings
it has the same language (`lang_kill`), and it is much smaller where the regex names the
markers, as the unmarked form of `findRe` does. -/
def kill : Cre → Cre
  | .word w => if w.all plainCode then .word w else .none
  | .range lo hi => if lo == hi && !plainCode lo then .none else .range lo hi
  | .concat a b => mkConcat (kill a) (kill b)
  | .union a b => mkUnion (kill a) (kill b)
  | .inter a b => mkInter (kill a) (kill b)
  | .comp a => mkComp (kill a)
  | .star a => .star (kill a)
  | .none => .none
  | .all => .all
  | .allchar => .allchar

theorem star_congr_plain {A B : RegLan}
    (h : ∀ u : List Char, (∀ c ∈ u, plainChar c = true) → A u → B u) :
    ∀ w : List Char, Star A w → (∀ c ∈ w, plainChar c = true) → Star B w := by
  intro w hw
  induction hw with
  | nil => exact fun _ => Star.nil
  | @cons u v hu _ ih =>
    intro hp
    exact Star.cons (h u (fun c hc => hp c (by simp [hc])) hu)
      (ih fun c hc => hp c (by simp [hc]))

theorem lang_kill : ∀ (r : Cre) (w : List Char), (∀ c ∈ w, plainChar c = true) →
    ((kill r).lang w ↔ r.lang w)
  | .none, _, _ => Iff.rfl
  | .all, _, _ => Iff.rfl
  | .allchar, _, _ => Iff.rfl
  | .word v, w, hp => by
    unfold kill
    split
    · exact Iff.rfl
    · rename_i hv
      simp only [lang, reNone, false_iff]
      intro hw
      apply hv
      rw [← hw, List.all_map]
      exact List.all_eq_true.mpr fun c hc => plainCode_toNat (hp c hc)
  | .range lo hi, w, hp => by
    unfold kill
    split
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hk
      obtain ⟨rfl, hk⟩ := hk
      simp only [lang, reNone, false_iff]
      rintro ⟨c, rfl, h1, h2⟩
      have : c.toNat = lo := by omega
      rw [← this, plainCode_toNat (hp c (by simp))] at hk
      cases hk
    · exact Iff.rfl
  | .concat a b, w, hp => by
    simp only [kill, lang_mkConcat, lang, reConcat]
    constructor
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u, v, rfl, (lang_kill a u fun c hc => hp c (by simp [hc])).mp hu,
        (lang_kill b v fun c hc => hp c (by simp [hc])).mp hv⟩
    · rintro ⟨u, v, rfl, hu, hv⟩
      exact ⟨u, v, rfl, (lang_kill a u fun c hc => hp c (by simp [hc])).mpr hu,
        (lang_kill b v fun c hc => hp c (by simp [hc])).mpr hv⟩
  | .union a b, w, hp => by
    simp only [kill, lang_mkUnion, lang, reUnion, lang_kill a w hp, lang_kill b w hp]
  | .inter a b, w, hp => by
    simp only [kill, lang_mkInter, lang, reInter, lang_kill a w hp, lang_kill b w hp]
  | .comp a, w, hp => by
    simp only [kill, lang_mkComp, lang, reComp, lang_kill a w hp]
  | .star a, w, hp => by
    simp only [kill, lang, reStar]
    exact ⟨fun h => star_congr_plain (fun u hu => (lang_kill a u hu).mp) w h hp,
      fun h => star_congr_plain (fun u hu => (lang_kill a u hu).mpr) w h hp⟩

end Cre

/-! ## The strings a regex finds -/

/-- A regex for the plain strings that `Regex.find r` finds. -/
def findCre (r : Regex) : Cre :=
  Cre.mkInter plainCre (Cre.kill (Cre.unmark (Cre.ofRe (findRe r.dropEmpty))))

theorem find_iff_findCre (r : Regex) (s : String) (hs : Plain s)
    (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true) :
    Regex.find r s = true ↔ (findCre r).lang s.toList := by
  rw [find_iff_inRe r s hs hrep hsafe, findCre, Cre.lang_mkInter]
  show InRe (mark s) (findRe r.dropEmpty).lang ↔
    plainCre.lang s.toList ∧
      (Cre.kill (Cre.unmark (Cre.ofRe (findRe r.dropEmpty)))).lang s.toList
  rw [Cre.lang_kill _ _ hs, Cre.lang_unmark, Cre.lang_ofRe]
  unfold InRe
  rw [FindBridge.toList_mark]
  exact ⟨fun h => ⟨lang_plainCre hs, h⟩, fun h => h.2⟩

-- The regex is only ever evaluated: proofs about it go through `find_iff_findCre`.
attribute [irreducible] findCre

theorem Cre.lang_mkComp_iff (a : Cre) (w : List Char) : (Cre.mkComp a).lang w ↔ ¬ a.lang w := by
  rw [Cre.lang_mkComp]; rfl

theorem Cre.lang_mkInter_iff (a b : Cre) (w : List Char) :
    (Cre.mkInter a b).lang w ↔ a.lang w ∧ b.lang w := by
  rw [Cre.lang_mkInter]; rfl

/-! ## Terms and their regexes -/

/-- A piece of a concatenation: the string of a variable, or a literal. -/
inductive Piece where
  | var (i : Nat)
  | lit (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- The strings `vals` are in the languages `res`, one by one. -/
def Holds : List String → List Cre → Prop
  | [], [] => True
  | x :: xs, r :: rs => r.lang x.toList ∧ Holds xs rs
  | _, _ => False

theorem Holds.get : ∀ {vals : List String} {res : List Cre}, Holds vals res →
    ∀ i, (res.getD i .all).lang (vals.getD i "").toList
  | [], [], _, i => by simp [Cre.lang, reAll]
  | x :: xs, r :: rs, ⟨h, hs⟩, i => by
    cases i with
    | zero => simpa using h
    | succ i => simpa using Holds.get hs i
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

def Piece.val (vals : List String) : Piece → String
  | .var i => vals.getD i ""
  | .lit s => s

def Piece.re (res : List Cre) : Piece → Cre
  | .var i => res.getD i .all
  | .lit s => .word (s.toList.map Char.toNat)

/-- The string of a term: the concatenation of its pieces. -/
def termVal (vals : List String) : List Piece → String
  | [] => ""
  | [p] => p.val vals
  | p :: t => p.val vals ++ termVal vals t

/-- A regex for a term, given a regex for each variable. -/
def termRe (res : List Cre) : List Piece → Cre
  | [] => .word []
  | [p] => p.re res
  | p :: t => Cre.mkConcat (p.re res) (termRe res t)

theorem lang_pieceRe {vals : List String} {res : List Cre} (h : Holds vals res) (p : Piece) :
    (p.re res).lang (p.val vals).toList := by
  cases p with
  | var i => exact h.get i
  | lit s => rfl

theorem lang_termRe {vals : List String} {res : List Cre} (h : Holds vals res) :
    ∀ t : List Piece, (termRe res t).lang (termVal vals t).toList
  | [] => by simp [termRe, termVal, Cre.lang]
  | [p] => lang_pieceRe h p
  | p :: q :: t => by
    show (Cre.mkConcat (p.re res) (termRe res (q :: t))).lang
      (p.val vals ++ termVal vals (q :: t)).toList
    rw [Cre.lang_mkConcat, String.toList_append]
    exact ⟨_, _, rfl, lang_pieceRe h p, lang_termRe h (q :: t)⟩

/-- Whether every string of the term is in `r`'s language, whatever the variables are in their
languages. -/
def entails (res : List Cre) (t : List Piece) (r : Cre) : Bool := Cre.incl (termRe res t) r

theorem entails_sound {vals : List String} {res : List Cre} {t : List Piece} {r : Cre}
    (h : Holds vals res) (hc : entails res t r = true) : r.lang (termVal vals t).toList :=
  Cre.incl_sound hc _ (lang_termRe h t)

/-! ## Inclusions, by evaluation or from a certificate -/

/-- Whether the certificate `T` shows that `a`'s language is included in `b`'s: the pair is in
the tree, and the tree is closed under derivatives (`Cre.closedT`). The kernel checks this much
faster than it runs `Cre.incl`, which also has to find the pairs. -/
def inclT (T : Cre.PTree) (a b : Cre) : Bool := T.find (a, b) && Cre.closedT T

theorem inclT_sound {T : Cre.PTree} {a b : Cre} (h : inclT T a b = true) (w : List Char)
    (ha : a.lang w) : b.lang w := by
  simp only [inclT, Bool.and_eq_true] at h
  exact Cre.closedT_sound T h.2 w a b (Cre.PTree.find_sound h.1) ha

/-- A string that `find` must find, from the regexes of its pieces. -/
theorem find_of_incl {r : Regex} {s : String} {vals : List String} {res : List Cre}
    {t : List Piece} (hs : Plain s) (hrep : r.dropEmpty.repFree = true)
    (hsafe : r.dropEmpty.anchorsSafe = true) (h : Holds vals res) (heq : s = termVal vals t)
    (hincl : ∀ w, (termRe res t).lang w → (findCre r).lang w) : Regex.find r s = true := by
  rw [find_iff_findCre r s hs hrep hsafe, heq]
  exact hincl _ (lang_termRe h t)

/-- A string that `find` cannot find, from the regexes of its pieces. -/
theorem find_false_of_incl {r : Regex} {s : String} {vals : List String} {res : List Cre}
    {t : List Piece} (hs : Plain s) (hrep : r.dropEmpty.repFree = true)
    (hsafe : r.dropEmpty.anchorsSafe = true) (h : Holds vals res) (heq : s = termVal vals t)
    (hincl : ∀ w, (termRe res t).lang w → (Cre.mkComp (findCre r)).lang w) :
    Regex.find r s = false := by
  cases hf : Regex.find r s with
  | false => rfl
  | true =>
    have h1 := (find_iff_findCre r s hs hrep hsafe).mp hf
    have h2 := (Cre.lang_mkComp_iff _ _).mp (hincl _ (lang_termRe h t))
    rw [← heq] at h2
    exact absurd h1 h2

/-- `find_of_incl` with `findCre r` written out as `L`. -/
theorem find_of_incl' {r : Regex} {L : Cre} {s : String} {vals : List String} {res : List Cre}
    {t : List Piece} (hL : findCre r = L) (hs : Plain s) (hrep : r.dropEmpty.repFree = true)
    (hsafe : r.dropEmpty.anchorsSafe = true) (h : Holds vals res) (heq : s = termVal vals t)
    (hincl : ∀ w, (termRe res t).lang w → L.lang w) : Regex.find r s = true :=
  find_of_incl hs hrep hsafe h heq (hL ▸ hincl)

/-- `find_false_of_incl` with `findCre r` written out as `L`. -/
theorem find_false_of_incl' {r : Regex} {L : Cre} {s : String} {vals : List String}
    {res : List Cre} {t : List Piece} (hL : findCre r = L) (hs : Plain s)
    (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (h : Holds vals res) (heq : s = termVal vals t)
    (hincl : ∀ w, (termRe res t).lang w → (Cre.mkComp L).lang w) : Regex.find r s = false :=
  find_false_of_incl hs hrep hsafe h heq (hL ▸ hincl)

/-- A string in a language that is empty: a contradiction. -/
theorem false_of_incl {a : Cre} {w : List Char} (ha : a.lang w)
    (hincl : ∀ w, a.lang w → Cre.none.lang w) : False :=
  hincl w ha

theorem false_of_find {r : Regex} {s : String} (h : Regex.find r s = true)
    (h' : Regex.find r s = false) : False := by
  rw [h] at h'; cases h'

/-! ## Other facts about a string, as languages -/

/-- The strings that are not empty. -/
def nonemptyCre : Cre := .concat .allchar .all

theorem lang_nonempty {s : String} (h : ¬ s = "") : nonemptyCre.lang s.toList := by
  cases hl : s.toList with
  | nil => exact absurd (String.toList_inj.mp (hl.trans String.toList_empty.symm)) h
  | cons c w => exact ⟨[c], w, rfl, rfl, trivial⟩

/-- Nothing, or anything that ends with a character that delimits AS numbers. -/
def endDelimCre : Cre :=
  .union (.word []) (.concat .all (.union (.word [32]) (.union (.word [44]) (.union (.word [123])
    (.union (.word [40]) (.word [91]))))))

/-- Nothing, or anything that starts with a character that delimits AS numbers. -/
def startDelimCre : Cre :=
  .union (.word []) (.concat (.union (.word [32]) (.union (.word [44]) (.union (.word [125])
    (.union (.word [41]) (.word [93]))))) .all)

/-- The strings that hold a string of `L` between delimiters: a rendered path that contains an
AS whose decimal string is in `L`. -/
def containsCre (L : Cre) : Cre := .concat endDelimCre (.concat L startDelimCre)

theorem endDelim_of {pre : String} (h : pre = "" ∨ AsPath.EndsDelim pre) :
    endDelimCre.lang pre.toList := by
  rcases h with rfl | ⟨q, hq⟩
  · exact .inl rfl
  · right
    rcases hq with h | h | h | h | h <;> subst h <;> rw [String.toList_append]
    · exact ⟨q.toList, _, rfl, trivial, .inl (show _ = _ by decide)⟩
    · exact ⟨q.toList, _, rfl, trivial, .inr (.inl (show _ = _ by decide))⟩
    · exact ⟨q.toList, _, rfl, trivial, .inr (.inr (.inl (show _ = _ by decide)))⟩
    · exact ⟨q.toList, _, rfl, trivial, .inr (.inr (.inr (.inl (show _ = _ by decide))))⟩
    · exact ⟨q.toList, _, rfl, trivial, .inr (.inr (.inr (.inr (show _ = _ by decide))))⟩

theorem startDelim_of {post : String} (h : post = "" ∨ AsPath.StartsDelim post) :
    startDelimCre.lang post.toList := by
  rcases h with rfl | ⟨q, hq⟩
  · exact .inl rfl
  · right
    rcases hq with h | h | h | h | h <;> subst h <;> rw [String.toList_append]
    · exact ⟨_, q.toList, rfl, .inl (show _ = _ by decide), trivial⟩
    · exact ⟨_, q.toList, rfl, .inr (.inl (show _ = _ by decide)), trivial⟩
    · exact ⟨_, q.toList, rfl, .inr (.inr (.inl (show _ = _ by decide))), trivial⟩
    · exact ⟨_, q.toList, rfl, .inr (.inr (.inr (.inl (show _ = _ by decide)))), trivial⟩
    · exact ⟨_, q.toList, rfl, .inr (.inr (.inr (.inr (show _ = _ by decide)))), trivial⟩

theorem lang_of_contains {x y : String} {L : Cre}
    (h : ∃ pre post, x = pre ++ y ++ post ∧ (pre = "" ∨ AsPath.EndsDelim pre) ∧
      (post = "" ∨ AsPath.StartsDelim post))
    (hy : L.lang y.toList) : (containsCre L).lang x.toList := by
  obtain ⟨pre, post, rfl, hpre, hpost⟩ := h
  exact ⟨pre.toList, y.toList ++ post.toList, by simp [String.toList_append], endDelim_of hpre,
    y.toList, post.toList, rfl, hy, startDelim_of hpost⟩

/-- The same, with the concatenation associated to the right. -/
theorem lang_of_contains' {x y : String} {L : Cre}
    (h : ∃ pre post, x = pre ++ (y ++ post) ∧ (pre = "" ∨ AsPath.EndsDelim pre) ∧
      (post = "" ∨ AsPath.StartsDelim post))
    (hy : L.lang y.toList) : (containsCre L).lang x.toList := by
  obtain ⟨pre, post, hx, hpre, hpost⟩ := h
  exact lang_of_contains ⟨pre, post, by rw [hx, String.append_assoc], hpre, hpost⟩ hy

/-- Two strings in languages with no common word are different. -/
theorem false_of_eq {a b : Cre} {x y : String} (h : x = y) (hx : a.lang x.toList)
    (hy : b.lang y.toList) (hincl : ∀ w, (Cre.mkInter a b).lang w → Cre.none.lang w) : False :=
  hincl _ ((Cre.lang_mkInter_iff a b _).mpr ⟨hx, h ▸ hy⟩)

/-- A term in a language that none of its strings is in: a contradiction. -/
theorem false_of_term_lang {s : String} {L : Cre} {vals : List String} {res : List Cre}
    {t : List Piece} (hl : L.lang s.toList) (h : Holds vals res) (heq : s = termVal vals t)
    (hincl : ∀ w, (Cre.mkInter (termRe res t) L).lang w → Cre.none.lang w) : False :=
  hincl _ ((Cre.lang_mkInter_iff _ _ _).mpr ⟨heq ▸ lang_termRe h t, hl⟩)

/-- Two terms said to be equal that have no string in common: a contradiction. -/
theorem false_of_term_eq {s s' : String} {vals : List String} {res : List Cre}
    {t t' : List Piece} (he : s = s') (h : Holds vals res) (heq : s = termVal vals t)
    (heq' : s' = termVal vals t')
    (hincl : ∀ w, (Cre.mkInter (termRe res t) (termRe res t')).lang w → Cre.none.lang w) :
    False :=
  hincl _ ((Cre.lang_mkInter_iff _ _ _).mpr
    ⟨heq ▸ lang_termRe h t, he ▸ heq' ▸ lang_termRe h t'⟩)

/-- A variable's language from a fact about `find`. -/
theorem lang_of_find {r : Regex} {s : String} (hs : Plain s)
    (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (h : Regex.find r s = true) : (findCre r).lang s.toList :=
  (find_iff_findCre r s hs hrep hsafe).mp h

theorem lang_of_find_false {r : Regex} {s : String} (hs : Plain s)
    (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (h : Regex.find r s = false) : (Cre.mkComp (findCre r)).lang s.toList := by
  refine (Cre.lang_mkComp_iff _ _).mpr fun hl => ?_
  rw [(find_iff_findCre r s hs hrep hsafe).mpr hl] at h
  cases h

/-- `lang_of_find` with `findCre r` written out as `L`. -/
theorem lang_of_find' {r : Regex} {L : Cre} {s : String} (hL : findCre r = L) (hs : Plain s)
    (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (h : Regex.find r s = true) : L.lang s.toList :=
  hL ▸ lang_of_find hs hrep hsafe h

theorem lang_of_find_false' {r : Regex} {L : Cre} {s : String} (hL : findCre r = L)
    (hs : Plain s) (hrep : r.dropEmpty.repFree = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (h : Regex.find r s = false) : (Cre.mkComp L).lang s.toList :=
  hL ▸ lang_of_find_false hs hrep hsafe h

/-- Two facts about one string. -/
theorem lang_inter {a b : Cre} {w : List Char} (ha : a.lang w) (hb : b.lang w) :
    (Cre.mkInter a b).lang w :=
  (Cre.lang_mkInter_iff a b w).mpr ⟨ha, hb⟩

/-- A string that is a literal. -/
theorem lang_of_eq_lit {x s : String} (h : x = s) :
    (Cre.word (s.toList.map Char.toNat)).lang x.toList := by
  subst h; rfl

/-- Nothing is known of a string. -/
theorem lang_all (w : List Char) : Cre.all.lang w := trivial

end LeanBatfish.Smt
