import LeanBatfishLib.Smt.SmtRe
import LeanBatfishLib.Smt.Private
import LeanBatfishLib.Smt.RegexIterate

/-!
# `Regex.find` as regular membership

`regexFindLowering` (in `Smt`) sends `Regex.find r s` to the SMT solver as membership of the
marked string `"\x02" ++ s ++ "\x03"` in `.* T(r) .*`, trusting that the two agree. This module
proves it, for every regex `r` whose repetitions are simple (`Regex.repOk`: `*`, `+`, `?` of something
without anchors) and whose anchors are apart, and every plain
string `s` (`find_iff_inRe`):

    Regex.find r s = true ↔ InRe (mark s) (findRe r.dropEmpty).lang

The proof goes through a declarative reading of Java's matching (`JMatch`), which `Regex.ends`
computes (`mem_ends`). A match of `r` from Java position `i` to `j` and a word of `r.toRe`'s
language between two positions of the marked string correspond: Java position `k` is marked
position `k + 1`, except that `^` at 0 consumes the marker at marked position 0 and `$` at the
end the marker after the last character. A marked match always reads back as a Java match
(`jmatch_of_seg`). The other way, a Java match is lifted by choosing, at each end, whether it
stands before or after a marker (`seg_of_jmatch`); this fails only when a match passes two
anchors with no character between them, as `^^`, `$$` or `$^` do, which `anchorsApart` rules
out. `anchorsSafe`, the check of the lowering, implies it (`anchorsApart_of_anchorsSafe`).

`find_to_inRe` rewrites the `Regex.find`s on literal regexes of a goal into memberships that
`crush` replays.
-/

namespace LeanBatfish.Smt

open LeanBatfish

namespace FindBridge

/-! ## Java's matching, declaratively -/

/-- `r` matches the characters `cs` from position `i` to position `j`, as Java matches on
strings without line terminators (`$` only at the end). -/
def JMatch (cs : List Char) : Regex → Nat → Nat → Prop
  | .empty, i, j => j = i
  | .chars c, i, j => ∃ h : i < cs.length, c.contains cs[i] = true ∧ j = i + 1
  | .seq a b, i, j => ∃ k, JMatch cs a i k ∧ JMatch cs b k j
  | .alt a b, i, j => JMatch cs a i j ∨ JMatch cs b i j
  | .rep a min max, i, j =>
    ∃ n, min ≤ n ∧ (∀ m, max = some m → n ≤ m) ∧ Chain (fun p q => JMatch cs a p q) n i j
  | .start, i, j => i = 0 ∧ j = i
  | .finish, i, j => i = cs.length ∧ j = i

/-- Every repetition is without bound (`*`, `+`, `{n,}`) or of at most once (`?`), of something that has no
anchor and matches at least one character. -/
def _root_.LeanBatfish.Regex.repOk : Regex → Bool
  | .rep a _ max => a.repOk && a.anchorFree && decide (1 ≤ a.minLen) && (max == none || max == some 1)
  | .seq a b | .alt a b => a.repOk && b.repOk
  | _ => true

theorem jmatch_minLen {cs : List Char} : ∀ (r : Regex) {i j : Nat}, JMatch cs r i j → i + r.minLen ≤ j
  | .empty, i, j, h => by simp only [JMatch] at h; simp [Regex.minLen, h]
  | .chars c, i, j, ⟨_, _, h⟩ => by simp [Regex.minLen, h]
  | .seq a b, i, j, ⟨k, h1, h2⟩ => by
    have := jmatch_minLen a h1; have := jmatch_minLen b h2; simp only [Regex.minLen]; omega
  | .alt a b, i, j, h => by
    simp only [Regex.minLen]
    rcases h with h | h
    · have := jmatch_minLen a h; omega
    · have := jmatch_minLen b h; omega
  | .rep a min max, i, j, ⟨n, hn, _, hc⟩ => by
    have := chain_minLen (fun p q h => jmatch_minLen a h) n i j hc
    simp only [Regex.minLen]
    have : min * a.minLen ≤ n * a.minLen := Nat.mul_le_mul_right _ hn
    omega
  | .start, i, j, ⟨_, h⟩ => by simp [Regex.minLen, h]
  | .finish, i, j, ⟨_, h⟩ => by simp [Regex.minLen, h]

theorem jmatch_end {cs : List Char} : ∀ (r : Regex) {i j : Nat}, JMatch cs r i j → j = i ∨ j ≤ cs.length
  | .empty, _, _, h => Or.inl h
  | .chars _, _, _, ⟨hi, _, h⟩ => Or.inr (by omega)
  | .seq a b, i, j, ⟨k, h1, h2⟩ => by
    rcases jmatch_end a h1 with h | h <;> rcases jmatch_end b h2 with h' | h' <;> omega
  | .alt a b, _, _, h => h.elim (jmatch_end a) (jmatch_end b)
  | .rep a _ _, i, j, ⟨n, _, _, hc⟩ => chain_bound (fun p q h => jmatch_end a h) n i j hc
  | .start, _, _, ⟨_, h⟩ => Or.inl h
  | .finish, _, _, ⟨_, h⟩ => Or.inl h

private theorem mem_foldl_union (y : Nat) (f : Nat → List Nat) : ∀ (L acc : List Nat),
    y ∈ L.foldl (fun acc k => (private% LeanBatfish.Regex.union) acc (f k)) acc ↔
      y ∈ acc ∨ ∃ k ∈ L, y ∈ f k
  | [], acc => by simp
  | z :: zs, acc => by
    rw [List.foldl_cons, mem_foldl_union y f zs, mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    simp only [or_assoc]

private theorem isLineTerminator_eq (c : Char) :
    (private% LeanBatfish.Regex.isLineTerminator) c =
      (c == '\n' || c == '\r' || c == '\u0085' || c == ' ' || c == ' ') := rfl

theorem mem_ends {cs : List Char} (hs : ∀ c ∈ cs, plainChar c = true) :
    ∀ (r : Regex), r.repOk = true → ∀ i j, j ∈ Regex.ends cs.toArray r i ↔ JMatch cs r i j
  | .empty, _, i, j => by simp [Regex.ends, JMatch]
  | .chars c, _, i, j => by
    simp only [Regex.ends, JMatch, List.size_toArray, List.getElem_toArray]
    split
    · split <;> simp_all
    · rename_i h
      simp only [List.not_mem_nil, false_iff, not_exists]
      intro h'; omega
  | .seq a b, h, i, j => by
    simp only [Regex.repOk, Bool.and_eq_true] at h
    simp only [Regex.ends, JMatch, mem_foldl_union, List.not_mem_nil, false_or]
    simp only [mem_ends hs a h.1, mem_ends hs b h.2]
  | .alt a b, h, i, j => by
    simp only [Regex.repOk, Bool.and_eq_true] at h
    simp only [Regex.ends, JMatch, mem_union, mem_ends hs a h.1, mem_ends hs b h.2]
  | .rep a min max, h, i, j => by
    simp only [Regex.repOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨ha, _⟩, hmin⟩, hmax⟩ := h
    simp only [Regex.ends, JMatch, List.size_toArray]
    have hstep : ∀ p q, q ∈ Regex.ends cs.toArray a p → p < q ∧ q ≤ cs.length := by
      intro p q hq
      have hq := (mem_ends hs a ha p q).mp hq
      have h1 := jmatch_minLen a hq
      rcases jmatch_end a hq with h2 | h2 <;> omega
    rcases hmax with rfl | rfl
    · rw [iterate_none _ cs.length hstep i min j]
      simp only [reduceCtorEq, false_implies, implies_true, true_and]
      exact exists_congr fun n => and_congr Iff.rfl (chain_congr (fun p q => mem_ends hs a ha p q) n i j)
    · rw [show cs.length + min + 1 = (cs.length + min) + 1 from rfl, iterate_one]
      simp only [Option.some.injEq, forall_eq']
      exact exists_congr fun n => by rw [chain_congr (fun p q => mem_ends hs a ha p q) n i j]
  | .start, _, i, j => by
    simp only [Regex.ends, JMatch]
    split <;> simp_all
  | .finish, _, i, j => by
    simp only [Regex.ends, JMatch, List.size_toArray, List.getElem_toArray, isLineTerminator_eq]
    split
    · simp_all
    · rename_i h0
      simp only [beq_iff_eq] at h0
      split
      · rename_i h1
        have hp := hs cs[i] (List.getElem_mem _)
        simp only [plainChar, Bool.not_eq_true', Bool.or_eq_false_iff] at hp
        simp [hp]
        omega
      · split
        · rename_i h2
          have hp := hs cs[i] (List.getElem_mem _)
          simp only [plainChar, Bool.not_eq_true', Bool.or_eq_false_iff] at hp
          simp [hp]
          omega
        · simp
          omega

theorem find_iff_jmatch (r : Regex) (s : String) (hs : Plain s) (hr : r.repOk = true) :
    Regex.find r s = true ↔ ∃ i ≤ s.toList.length, ∃ j, JMatch s.toList r i j := by
  simp only [Regex.find, List.any_eq_true, List.mem_range, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem, List.size_toArray]
  simp only [mem_ends hs r hr]
  constructor
  · rintro ⟨i, hi, j, hj⟩; exact ⟨i, by omega, j, hj⟩
  · rintro ⟨i, hi, j, hj⟩; exact ⟨i, by omega, j, hj⟩

theorem jmatch_dropEmpty (cs : List Char) : ∀ (r : Regex) (i j : Nat),
    JMatch cs r.dropEmpty i j ↔ JMatch cs r i j
  | .seq a b, i, j => by
    have ha := jmatch_dropEmpty cs a
    have hb := jmatch_dropEmpty cs b
    simp only [Regex.dropEmpty]
    split
    · rename_i h
      simp only [JMatch, ← ha, h, ← hb, exists_eq_left]
    · rename_i h _
      simp only [JMatch, ← ha, h, ← hb, exists_eq_right']
    · simp only [JMatch, ha, hb]
  | .alt a b, i, j => by
    simp only [Regex.dropEmpty, JMatch, jmatch_dropEmpty cs a, jmatch_dropEmpty cs b]
  | .rep a _ _, i, j => by
    simp only [Regex.dropEmpty, JMatch]
    exact exists_congr fun n => by rw [chain_congr (fun p q => jmatch_dropEmpty cs a p q) n i j]
  | .empty, _, _ | .chars _, _, _ | .start, _, _ | .finish, _, _ => Iff.rfl

theorem anchorFree_dropEmpty : ∀ (r : Regex), r.dropEmpty.anchorFree = r.anchorFree
  | .seq a b => by
    have ha := anchorFree_dropEmpty a
    have hb := anchorFree_dropEmpty b
    simp only [Regex.dropEmpty, Regex.anchorFree, ← ha, ← hb]
    split <;> simp_all [Regex.anchorFree]
  | .alt a b => by simp [Regex.dropEmpty, Regex.anchorFree, anchorFree_dropEmpty a, anchorFree_dropEmpty b]
  | .rep a _ _ => by simp [Regex.dropEmpty, Regex.anchorFree, anchorFree_dropEmpty a]
  | .empty | .chars _ | .start | .finish => rfl

theorem minLen_dropEmpty : ∀ (r : Regex), r.dropEmpty.minLen = r.minLen
  | .seq a b => by
    have ha := minLen_dropEmpty a
    have hb := minLen_dropEmpty b
    simp only [Regex.dropEmpty, Regex.minLen, ← ha, ← hb]
    split <;> simp_all [Regex.minLen]
  | .alt a b => by simp [Regex.dropEmpty, Regex.minLen, minLen_dropEmpty a, minLen_dropEmpty b]
  | .rep a _ _ => by simp [Regex.dropEmpty, Regex.minLen, minLen_dropEmpty a]
  | .empty | .chars _ | .start | .finish => rfl

theorem repOk_of_dropEmpty : ∀ (r : Regex), r.dropEmpty.repOk = true → r.repOk = true
  | .seq a b, h => by
    have ha := repOk_of_dropEmpty a
    have hb := repOk_of_dropEmpty b
    simp only [Regex.dropEmpty] at h
    simp only [Regex.repOk, Bool.and_eq_true]
    split at h
    · rename_i h1; exact ⟨ha (by rw [h1]; rfl), hb h⟩
    · rename_i h1 _; exact ⟨ha h, hb (by rw [h1]; rfl)⟩
    · simp only [Regex.repOk, Bool.and_eq_true] at h; exact ⟨ha h.1, hb h.2⟩
  | .alt a b, h => by
    simp only [Regex.dropEmpty, Regex.repOk, Bool.and_eq_true] at h ⊢
    exact ⟨repOk_of_dropEmpty a h.1, repOk_of_dropEmpty b h.2⟩
  | .rep a _ _, h => by
    simp only [Regex.dropEmpty, Regex.repOk, Bool.and_eq_true, anchorFree_dropEmpty, minLen_dropEmpty] at h ⊢
    exact ⟨⟨⟨repOk_of_dropEmpty a h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | .empty, _ | .chars _, _ | .start, _ | .finish, _ => rfl

/-! ## The marked string -/

/-- The marked string, as a list: `^`'s marker, the characters, `$`'s marker. -/
def markL (cs : List Char) : List Char := '\x02' :: (cs ++ ['\x03'])

theorem toList_mark (s : String) : (mark s).toList = markL s.toList := by
  rw [mark, String.toList_append, String.toList_append]
  rfl

/-- `u` is the part of `w` from position `p` to position `q`. -/
def Seg (w : List Char) (p q : Nat) (u : List Char) : Prop :=
  q = p + u.length ∧ q ≤ w.length ∧ w.drop p = u ++ w.drop q

theorem Seg.append {w : List Char} {p k q : Nat} {u v : List Char}
    (h1 : Seg w p k u) (h2 : Seg w k q v) : Seg w p q (u ++ v) := by
  obtain ⟨e1, _, d1⟩ := h1
  obtain ⟨e2, b2, d2⟩ := h2
  refine ⟨by simp; omega, b2, ?_⟩
  rw [d1, d2, List.append_assoc]

theorem Seg.split {w : List Char} {p q : Nat} {u v : List Char} (h : Seg w p q (u ++ v)) :
    Seg w p (p + u.length) u ∧ Seg w (p + u.length) q v := by
  obtain ⟨e, b, d⟩ := h
  simp only [List.length_append] at e
  have d' : w.drop (p + u.length) = v ++ w.drop q := by
    rw [← List.drop_drop, d, List.append_assoc, List.drop_left]
  exact ⟨⟨rfl, by omega, by rw [d, d', List.append_assoc]⟩, ⟨by omega, b, d'⟩⟩

theorem Seg.nil {w : List Char} {p : Nat} (h : p ≤ w.length) : Seg w p p [] :=
  ⟨by simp, h, by simp⟩

theorem Seg.getElem? {w : List Char} {p q : Nat} {ch : Char} (h : Seg w p q [ch]) :
    q = p + 1 ∧ w[p]? = some ch := by
  obtain ⟨e, _, d⟩ := h
  refine ⟨e, ?_⟩
  have := congrArg (·[0]?) d
  simpa [List.getElem?_drop] using this

theorem Seg.of_getElem {w : List Char} {p : Nat} (h : p < w.length) :
    Seg w p (p + 1) [w[p]] :=
  ⟨rfl, h, by rw [List.drop_eq_getElem_cons h]; rfl⟩

theorem markL_getElem? (cs : List Char) (p : Nat) :
    (markL cs)[p]? = if p = 0 then some '\x02' else if p ≤ cs.length then cs[p - 1]?
      else if p = cs.length + 1 then some '\x03' else none := by
  rcases p with _ | p
  · simp [markL]
  · simp only [markL, List.getElem?_cons_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : p < cs.length
    · rw [List.getElem?_append_left h]
      simp [show p + 1 ≤ cs.length by omega]
    · rw [List.getElem?_append_right (by omega)]
      simp only [show ¬ p + 1 ≤ cs.length by omega, ite_false]
      by_cases h' : p = cs.length
      · subst h'; simp
      · simp only [show ¬ p + 1 = cs.length + 1 by omega, ite_false]
        simp only [List.getElem?_eq_none_iff, List.length_singleton]
        omega

theorem charRangesRe_lang : ∀ (rs : List (Char × Char)) (w : List Char),
    (charRangesRe rs).lang w ↔ ∃ ch, w = [ch] ∧ ∃ lo hi, (lo, hi) ∈ rs ∧ lo ≤ ch ∧ ch ≤ hi
  | [], w => by simp [charRangesRe, Re.lang, reNone]
  | [(a, b)], w => by
    simp only [charRangesRe, Re.lang, reRange, String.toList_singleton, List.mem_singleton,
      Prod.mk.injEq, List.cons.injEq, and_true]
    constructor
    · rintro ⟨_, _, c, rfl, rfl, rfl, h1, h2⟩; exact ⟨c, rfl, _, _, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c, rfl, _, _, ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨_, _, c, rfl, rfl, rfl, h1, h2⟩
  | (a, b) :: r :: rs, w => by
    rw [show charRangesRe ((a, b) :: r :: rs) =
      .union (.range (String.singleton a) (String.singleton b)) (charRangesRe (r :: rs)) from rfl]
    simp only [Re.lang, reUnion]
    rw [charRangesRe_lang (r :: rs) w]
    simp only [reRange, String.toList_singleton, List.cons.injEq, and_true, List.mem_cons,
      Prod.mk.injEq]
    constructor
    · rintro (⟨_, _, c, rfl, rfl, rfl, h1, h2⟩ | ⟨c, rfl, lo, hi, hm, h1, h2⟩)
      · exact ⟨c, rfl, _, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨c, rfl, lo, hi, Or.inr hm, h1, h2⟩
    · rintro ⟨c, rfl, lo, hi, (⟨rfl, rfl⟩ | hm), h1, h2⟩
      · exact Or.inl ⟨_, _, c, rfl, rfl, rfl, h1, h2⟩
      · exact Or.inr ⟨c, rfl, lo, hi, hm, h1, h2⟩

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem markersRe_lang (w : List Char) : markersRe.lang w ↔ w = ['\x02'] ∨ w = ['\x03'] :=
  Iff.rfl

theorem contains_iff (c : CharClass) (ch : Char) :
    c.contains ch = true ↔
      ((∃ lo hi, (lo, hi) ∈ c.ranges.toList ∧ lo ≤ ch ∧ ch ≤ hi) ↔ c.negated = false) := by
  unfold CharClass.contains
  have hany : (c.ranges.any fun (lo, hi) => lo ≤ ch && ch ≤ hi) = true ↔
      ∃ lo hi, (lo, hi) ∈ c.ranges.toList ∧ lo ≤ ch ∧ ch ≤ hi := by
    rw [← Array.any_toList, List.any_eq_true]
    constructor
    · rintro ⟨⟨lo, hi⟩, hm, h⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨lo, hi, hm, h⟩
    · rintro ⟨lo, hi, hm, h⟩
      exact ⟨(lo, hi), hm, by simp [h]⟩
  revert hany
  generalize (c.ranges.any fun (lo, hi) => lo ≤ ch && ch ≤ hi) = b
  intro hany
  rw [← hany]
  cases b <;> cases c.negated <;> simp

theorem classRe_lang (c : CharClass) (w : List Char) :
    (classRe c).lang w ↔ ∃ ch, w = [ch] ∧ c.contains ch = true ∧ ch ≠ '\x02' ∧ ch ≠ '\x03' := by
  obtain ⟨ranges, negated⟩ := c
  simp only [contains_iff]
  have h2 : ('\x02' : Char).toNat = 2 := rfl
  have h3 : ('\x03' : Char).toNat = 3 := rfl
  cases negated
  · simp only [classRe, Bool.false_eq_true, ite_false, iff_true]
    split
    · rename_i hall
      rw [charRangesRe_lang]
      constructor
      · rintro ⟨ch, rfl, lo, hi, hm, h1, h2'⟩
        have := List.all_eq_true.mp hall _ hm
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        refine ⟨ch, rfl, ⟨lo, hi, hm, h1, h2'⟩, ?_, ?_⟩
        · rintro rfl; rw [char_le_iff, h2] at h1 h2'; omega
        · rintro rfl; rw [char_le_iff, h3] at h1 h2'; omega
      · rintro ⟨ch, rfl, ⟨lo, hi, hm, h1, h2⟩, -, -⟩
        exact ⟨ch, rfl, lo, hi, hm, h1, h2⟩
    · simp only [Re.lang, reInter, reComp, markersRe_lang, charRangesRe_lang]
      constructor
      · rintro ⟨⟨ch, rfl, h⟩, hm⟩
        simp only [List.cons.injEq, and_true, not_or] at hm
        exact ⟨ch, rfl, h, hm⟩
      · rintro ⟨ch, rfl, h, hm⟩
        simp only [List.cons.injEq, and_true, not_or]
        exact ⟨⟨ch, rfl, h⟩, hm⟩
  · simp only [classRe, ite_true, Re.lang, reInter, reComp, reAllChar, reUnion, markersRe_lang,
      charRangesRe_lang, Bool.true_eq_false, iff_false]
    constructor
    · rintro ⟨hl, hm⟩
      match w, hl with
      | [ch], _ =>
        simp only [List.cons.injEq, and_true, exists_eq_left', not_or] at hm
        exact ⟨ch, rfl, hm⟩
    · rintro ⟨ch, rfl, h, hm⟩
      simp only [List.length_singleton, List.cons.injEq, and_true, exists_eq_left', not_or,
        true_and]
      exact ⟨h, hm⟩

theorem markL_length (cs : List Char) : (markL cs).length = cs.length + 2 := by
  simp [markL]

/-- A position of the marked string read as a Java position: the markers' positions go to the
ends. -/
def proj (n p : Nat) : Nat := min (p - 1) n

theorem not_marker {cs : List Char} (hs : ∀ c ∈ cs, plainChar c = true) {k : Nat}
    {ch : Char} (h : cs[k]? = some ch) : ch ≠ '\x02' ∧ ch ≠ '\x03' := by
  have hp := hs ch (List.mem_of_getElem? h)
  constructor <;> (rintro rfl; revert hp; decide)

/-! ## Repetitions as languages -/

/-- A concatenation of `n` words of `A`. -/
def Pow (A : RegLan) : Nat → List Char → Prop
  | 0, w => w = []
  | n + 1, w => ∃ u v, w = u ++ v ∧ A u ∧ Pow A n v

theorem pow_lang (r : Re) : ∀ (n : Nat) (w : List Char), (r.pow n).lang w ↔ Pow r.lang n w
  | 0, w => by simp [Re.pow, Re.lang, reStr, Pow]
  | n + 1, w => by simp only [Re.pow, Re.lang, reConcat, Pow, pow_lang r n]

theorem star_iff_pow {A : RegLan} {w : List Char} : Star A w ↔ ∃ n, Pow A n w := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0, rfl⟩
    | cons hu _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, _, _, rfl, hu, hn⟩
  · rintro ⟨n, h⟩
    induction n generalizing w with
    | zero => simp only [Pow] at h; subst h; exact .nil
    | succ n ih => obtain ⟨u, v, rfl, hu, hv⟩ := h; exact .cons hu (ih hv)

theorem pow_add {A : RegLan} : ∀ (m n : Nat) (w : List Char),
    (∃ u v, w = u ++ v ∧ Pow A m u ∧ Pow A n v) ↔ Pow A (m + n) w
  | 0, n, w => by
    simp only [Pow, Nat.zero_add]
    constructor
    · rintro ⟨_, v, rfl, rfl, hv⟩; exact hv
    · intro h; exact ⟨[], w, rfl, rfl, h⟩
  | m + 1, n, w => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [Pow, ← pow_add m n]
    constructor
    · rintro ⟨_, v, rfl, ⟨u1, u2, rfl, h1, h2⟩, hv⟩
      exact ⟨u1, u2 ++ v, by simp, h1, u2, v, rfl, h2, hv⟩
    · rintro ⟨u1, _, rfl, h1, u2, v, rfl, h2, hv⟩
      exact ⟨u1 ++ u2, v, by simp, ⟨u1, u2, rfl, h1, h2⟩, hv⟩

/-- The language of a repetition: concatenations of as many words as it allows. -/
theorem rep_lang (r : Re) (min : Nat) {max : Option Nat} (hmax : max = none ∨ max = some 1) (w : List Char) :
    (r.rep min max).lang w ↔ ∃ n, min ≤ n ∧ (∀ m, max = some m → n ≤ m) ∧ Pow r.lang n w := by
  rcases hmax with rfl | rfl
  · simp only [Re.rep, Re.lang, reConcat, pow_lang, reStar, star_iff_pow, reduceCtorEq, false_implies,
      implies_true, true_and]
    constructor
    · rintro ⟨u, v, rfl, hu, n, hv⟩
      exact ⟨min + n, by omega, (pow_add _ _ _).mp ⟨u, v, rfl, hu, hv⟩⟩
    · rintro ⟨n, hn, h⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := (pow_add min (n - min) w).mpr (by rwa [show min + (n - min) = n by omega])
      exact ⟨u, v, rfl, hu, _, hv⟩
  · simp only [Re.rep, Option.some.injEq, forall_eq']
    have h1 : ∀ w, Pow r.lang 1 w ↔ r.lang w := fun w => by
      constructor
      · rintro ⟨u, _, rfl, hu, rfl⟩; simpa using hu
      · intro h; exact ⟨w, [], by simp, h, rfl⟩
    split
    · subst min
      simp only [Re.lang, reUnion, reStr]
      constructor
      · rintro (h | h)
        · exact ⟨0, by omega, by omega, by simp only [Pow]; simpa using h⟩
        · exact ⟨1, by omega, by omega, (h1 w).mpr h⟩
      · rintro ⟨n, _, hn, h⟩
        rcases n with _ | _ | n
        · exact Or.inl (by simpa [Pow] using h)
        · exact Or.inr ((h1 w).mp h)
        · omega
    · split
      · subst min
        constructor
        · intro h; exact ⟨1, by omega, by omega, (h1 w).mpr h⟩
        · rintro ⟨n, hn, hn', h⟩
          have : n = 1 := by omega
          subst this
          exact (h1 w).mp h
      · simp only [Re.lang, reNone, false_iff, not_exists, not_and]
        intro n h1 h2; omega

theorem jmatch_of_seg {cs : List Char} (hs : ∀ c ∈ cs, plainChar c = true) :
    ∀ (r : Regex) {p q : Nat} {u : List Char}, Seg (markL cs) p q u → r.toRe.lang u →
      JMatch cs r (proj cs.length p) (proj cs.length q)
  | .empty, p, q, u, hseg, hu => by
    have hu' : u = [] := hu
    subst hu'
    obtain ⟨e, _, _⟩ := hseg
    simp only [List.length_nil, Nat.add_zero] at e
    subst e
    rfl
  | .chars c, p, q, u, hseg, hu => by
    obtain ⟨ch, rfl, hc, h2, h3⟩ := (classRe_lang c u).mp hu
    obtain ⟨rfl, hget⟩ := hseg.getElem?
    rw [markL_getElem?] at hget
    split at hget
    · cases hget; exact absurd rfl h2
    split at hget
    · rename_i h0 hle
      have hlt : p - 1 < cs.length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      have e1 : proj cs.length p = p - 1 := by simp only [proj]; omega
      have e2 : proj cs.length (p + 1) = p - 1 + 1 := by simp only [proj]; omega
      rw [e1, e2]
      exact ⟨hlt, hget ▸ hc, rfl⟩
    split at hget
    · cases hget; exact absurd rfl h3
    · cases hget
  | .seq a b, p, q, u, hseg, hu => by
    obtain ⟨u1, u2, rfl, h1, h2⟩ := hu
    obtain ⟨s1, s2⟩ := hseg.split
    exact ⟨_, jmatch_of_seg hs a s1 h1, jmatch_of_seg hs b s2 h2⟩
  | .alt a b, p, q, u, hseg, hu =>
    hu.elim (fun h => Or.inl (jmatch_of_seg hs a hseg h))
      (fun h => Or.inr (jmatch_of_seg hs b hseg h))
  | .rep a min max, p, q, u, hseg, hu => by
    have hmax : max = none ∨ max = some 1 := by
      rcases max with _ | _ | _ | m
      · exact Or.inl rfl
      · exact hu.elim
      · exact Or.inr rfl
      · exact hu.elim
    obtain ⟨n, h1, h2, hp⟩ := (rep_lang _ _ hmax _).mp hu
    refine ⟨n, h1, h2, ?_⟩
    clear h1 h2 hu
    induction n generalizing p u with
    | zero =>
      simp only [Pow] at hp
      subst hp
      obtain ⟨e, _, _⟩ := hseg
      simp only [List.length_nil, Nat.add_zero] at e
      subst e
      rfl
    | succ n ih =>
      obtain ⟨u1, u2, rfl, hu1, hu2⟩ := hp
      obtain ⟨s1, s2⟩ := hseg.split
      exact ⟨_, jmatch_of_seg hs a s1 hu1, ih _ _ s2 hu2⟩
  | .start, p, q, u, hseg, hu => by
    have hu' : u = ['\x02'] := hu
    subst hu'
    obtain ⟨rfl, hget⟩ := hseg.getElem?
    rw [markL_getElem?] at hget
    split at hget
    · subst p; exact ⟨rfl, rfl⟩
    split at hget
    · exact absurd rfl (not_marker hs hget).1
    split at hget
    · cases hget
    · cases hget
  | .finish, p, q, u, hseg, hu => by
    have hu' : u = ['\x03'] := hu
    subst hu'
    obtain ⟨rfl, hget⟩ := hseg.getElem?
    rw [markL_getElem?] at hget
    split at hget
    · cases hget
    split at hget
    · exact absurd rfl (not_marker hs hget).2
    split at hget
    · subst p; simp [JMatch, proj]
    · cases hget

/-! ## Anchors apart -/

/-- Some match of `r` may consume no character. -/
def _root_.LeanBatfish.Regex.nullable : Regex → Bool
  | .empty | .start | .finish => true
  | .chars _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .rep a min _ => min == 0 || a.nullable

/-- Some match of `r` may pass an anchor before its first character. -/
def _root_.LeanBatfish.Regex.anchorAtStart : Regex → Bool
  | .start | .finish => true
  | .seq a b => a.anchorAtStart || (a.nullable && b.anchorAtStart)
  | .alt a b => a.anchorAtStart || b.anchorAtStart
  | .rep a _ _ => a.anchorAtStart
  | _ => false

/-- Some match of `r` may pass an anchor after its last character. -/
def _root_.LeanBatfish.Regex.anchorAtEnd : Regex → Bool
  | .start | .finish => true
  | .seq a b => b.anchorAtEnd || (b.nullable && a.anchorAtEnd)
  | .alt a b => a.anchorAtEnd || b.anchorAtEnd
  | .rep a _ _ => a.anchorAtEnd
  | _ => false

/-- No match of `r` passes two anchors without a character between them. -/
def _root_.LeanBatfish.Regex.anchorsApart : Regex → Bool
  | .seq a b => a.anchorsApart && b.anchorsApart && !(a.anchorAtEnd && b.anchorAtStart)
  | .alt a b => a.anchorsApart && b.anchorsApart
  | .rep a _ _ => a.anchorsApart && !(a.anchorAtEnd && a.anchorAtStart)
  | _ => true

theorem of_anchorFree : ∀ (r : Regex), r.anchorFree = true →
    r.anchorAtStart = false ∧ r.anchorAtEnd = false ∧ r.anchorsApart = true
  | .empty, _ | .chars _, _ => ⟨rfl, rfl, rfl⟩
  | .start, h | .finish, h => by simp [Regex.anchorFree] at h
  | .seq a b, h | .alt a b, h => by
    simp only [Regex.anchorFree, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := of_anchorFree a h.1
    obtain ⟨b1, b2, b3⟩ := of_anchorFree b h.2
    simp [Regex.anchorAtStart, Regex.anchorAtEnd, Regex.anchorsApart, a1, a2, a3, b1, b2, b3]
  | .rep a _ _, h => by
    simp only [Regex.anchorFree] at h
    obtain ⟨a1, a2, a3⟩ := of_anchorFree a h
    simp [Regex.anchorAtStart, Regex.anchorAtEnd, Regex.anchorsApart, a1, a2, a3]

theorem jmatch_le {cs : List Char} : ∀ (r : Regex) {i j : Nat}, JMatch cs r i j → i ≤ j
  | .empty, _, _, h => by simp only [JMatch] at h; omega
  | .chars _, _, _, ⟨_, _, h⟩ => by omega
  | .seq a b, _, _, ⟨_, h1, h2⟩ => Nat.le_trans (jmatch_le a h1) (jmatch_le b h2)
  | .alt a b, _, _, h => h.elim (jmatch_le a) (jmatch_le b)
  | .rep a _ _, i, j, ⟨n, _, _, hc⟩ => by
    have := chain_minLen (d := 0) (fun p q h => by have := jmatch_le a h; omega) n i j hc
    omega
  | .start, _, _, ⟨_, h⟩ => by omega
  | .finish, _, _, ⟨_, h⟩ => by omega

theorem jmatch_bound {cs : List Char} :
    ∀ (r : Regex) {i j : Nat}, JMatch cs r i j → i ≤ cs.length → j ≤ cs.length
  | .empty, _, _, h, hi => by simp only [JMatch] at h; omega
  | .chars _, _, _, ⟨hl, _, h⟩, _ => by omega
  | .seq a b, _, _, ⟨_, h1, h2⟩, hi => jmatch_bound b h2 (jmatch_bound a h1 hi)
  | .alt a b, _, _, h, hi => h.elim (jmatch_bound a · hi) (jmatch_bound b · hi)
  | .rep a _ _, i, j, ⟨n, _, _, hc⟩, hi => by
    rcases chain_bound (fun p q h => jmatch_end a h) n i j hc with h | h <;> omega
  | .start, _, _, ⟨_, h⟩, hi => by omega
  | .finish, _, _, ⟨_, h⟩, hi => by omega

/-- A chain of matches that ends where it starts stays there. -/
theorem chain_stays {cs : List Char} (a : Regex) : ∀ {n i : Nat},
    Chain (fun p q => JMatch cs a p q) (n + 1) i i → JMatch cs a i i ∧ Chain (fun p q => JMatch cs a p q) n i i := by
  rintro n i ⟨k, hk, hc⟩
  have h1 := jmatch_le a hk
  have h2 := chain_minLen (d := 0) (fun p q h => by have := jmatch_le a h; omega) n k i hc
  have : k = i := by omega
  subst this
  exact ⟨hk, hc⟩

theorem nullable_of_jmatch {cs : List Char} :
    ∀ (r : Regex) {i : Nat}, JMatch cs r i i → r.nullable = true
  | .empty, _, _ | .start, _, _ | .finish, _, _ => rfl
  | .chars _, _, ⟨_, _, h⟩ => by omega
  | .seq a b, _, ⟨k, h1, h2⟩ => by
    have := jmatch_le a h1
    have := jmatch_le b h2
    have hk : k = _ := Nat.le_antisymm (by omega) (by omega)
    subst hk
    simp [Regex.nullable, nullable_of_jmatch a h1, nullable_of_jmatch b h2]
  | .alt a b, _, h => by
    simp only [Regex.nullable, Bool.or_eq_true]
    exact h.elim (fun h => Or.inl (nullable_of_jmatch a h)) (fun h => Or.inr (nullable_of_jmatch b h))
  | .rep a min _, _, ⟨n, hn, _, hc⟩ => by
    simp only [Regex.nullable, Bool.or_eq_true, beq_iff_eq]
    cases n with
    | zero => exact Or.inl (by omega)
    | succ n => exact Or.inr (nullable_of_jmatch a (chain_stays a hc).1)

/-- A match that consumes nothing and passes no anchor at one of its ends passes none: it is
the empty word. -/
theorem lang_nil_of_jmatch {cs : List Char} :
    ∀ (r : Regex) {i : Nat}, r.repOk = true → JMatch cs r i i →
      (r.anchorAtStart = false ∨ r.anchorAtEnd = false) → r.toRe.lang []
  | .empty, _, _, _, _ => rfl
  | .chars _, _, _, ⟨_, _, h⟩, _ => by omega
  | .start, _, _, _, h => by simp [Regex.anchorAtStart, Regex.anchorAtEnd] at h
  | .finish, _, _, _, h => by simp [Regex.anchorAtStart, Regex.anchorAtEnd] at h
  | .seq a b, _, hr, ⟨k, h1, h2⟩, h => by
    simp only [Regex.repOk, Bool.and_eq_true] at hr
    have := jmatch_le a h1
    have := jmatch_le b h2
    have hk : k = _ := Nat.le_antisymm (by omega) (by omega)
    subst hk
    have na := nullable_of_jmatch a h1
    have nb := nullable_of_jmatch b h2
    simp only [Regex.anchorAtStart, Regex.anchorAtEnd, na, nb, Bool.true_and,
      Bool.or_eq_false_iff] at h
    refine ⟨[], [], rfl, lang_nil_of_jmatch a hr.1 h1 ?_, lang_nil_of_jmatch b hr.2 h2 ?_⟩
    · rcases h with h | h
      · exact Or.inl h.1
      · exact Or.inr h.2
    · rcases h with h | h
      · exact Or.inl h.2
      · exact Or.inr h.1
  | .alt a b, _, hr, h, ha => by
    simp only [Regex.repOk, Bool.and_eq_true] at hr
    simp only [Regex.anchorAtStart, Regex.anchorAtEnd, Bool.or_eq_false_iff] at ha
    rcases h with h | h
    · exact Or.inl (lang_nil_of_jmatch a hr.1 h (ha.imp (·.1) (·.1)))
    · exact Or.inr (lang_nil_of_jmatch b hr.2 h (ha.imp (·.2) (·.2)))
  | .rep a min max, _, hr, ⟨n, h1, h2, hc⟩, _ => by
    -- The body matches at least one character, so there is no round.
    simp only [Regex.repOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hr
    cases n with
    | zero => exact (rep_lang _ _ hr.2 _).mpr ⟨0, h1, h2, rfl⟩
    | succ n =>
      have := jmatch_minLen a (chain_stays a hc).1
      omega

/-- A position of the marked string as a Java position `k` and a phase: before `^`'s marker
(0, only at 0), between the markers (1), after `$`'s marker (2, only at the end). The marked
position is `k + phase`. -/
def Valid (n k p : Nat) : Prop := k ≤ n ∧ p ≤ 2 ∧ (p = 0 → k = 0) ∧ (p = 2 → k = n)

theorem seg_of_jmatch {cs : List Char} (hs : ∀ c ∈ cs, plainChar c = true) :
    ∀ (r : Regex), r.repOk = true → r.anchorsApart = true → ∀ {i j : Nat}, JMatch cs r i j → i ≤ cs.length →
      ∃ pi pj u, Valid cs.length i pi ∧ Valid cs.length j pj ∧
        (pi = 1 ∨ (pi = 0 ∧ r.anchorAtStart = true)) ∧
        (pj = 1 ∨ (pj = 2 ∧ r.anchorAtEnd = true)) ∧
        Seg (markL cs) (i + pi) (j + pj) u ∧ r.toRe.lang u
  | .empty, _, _, i, j, h, hi => by
    simp only [JMatch] at h
    subst h
    refine ⟨1, 1, [], ⟨hi, by omega, by omega, by omega⟩, ⟨hi, by omega, by omega, by omega⟩,
      Or.inl rfl, Or.inl rfl, Seg.nil (by rw [markL_length]; omega), rfl⟩
  | .chars c, _, _, i, j, ⟨hl, hc, hj⟩, hi => by
    subst hj
    have hw : (markL cs)[i + 1]'(by rw [markL_length]; omega) = cs[i] := by
      simp [markL, List.getElem_append_left hl]
    have hseg := Seg.of_getElem (w := markL cs) (p := i + 1) (by rw [markL_length]; omega)
    rw [hw] at hseg
    have hp := not_marker hs (List.getElem?_eq_getElem hl)
    refine ⟨1, 1, [cs[i]], ⟨hi, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl, Or.inl rfl, hseg, ?_⟩
    exact (classRe_lang c _).mpr ⟨cs[i], rfl, hc, hp⟩
  | .start, _, _, i, j, ⟨hi0, hj⟩, hi => by
    subst hi0; subst hj
    have hseg := Seg.of_getElem (w := markL cs) (p := 0) (by rw [markL_length]; omega)
    refine ⟨0, 1, ['\x02'], ⟨hi, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩, Or.inr ⟨rfl, rfl⟩, Or.inl rfl, hseg, rfl⟩
  | .finish, _, _, i, j, ⟨hin, hj⟩, hi => by
    subst hin; subst hj
    have hw : (markL cs)[cs.length + 1]'(by rw [markL_length]; omega) = '\x03' := by
      simp [markL]
    have hseg := Seg.of_getElem (w := markL cs) (p := cs.length + 1) (by rw [markL_length]; omega)
    rw [hw] at hseg
    refine ⟨1, 2, ['\x03'], ⟨hi, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl, Or.inr ⟨rfl, rfl⟩, hseg, rfl⟩
  | .alt a b, hr, hsafe, i, j, h, hi => by
    simp only [Regex.repOk, Bool.and_eq_true] at hr
    simp only [Regex.anchorsApart, Bool.and_eq_true] at hsafe
    simp only [Regex.anchorAtStart, Regex.anchorAtEnd, Bool.or_eq_true]
    rcases h with h | h
    · obtain ⟨pi, pj, u, v1, v2, e1, e2, hseg, hu⟩ := seg_of_jmatch hs a hr.1 hsafe.1 h hi
      exact ⟨pi, pj, u, v1, v2, e1.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩),
        e2.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩), hseg, Or.inl hu⟩
    · obtain ⟨pi, pj, u, v1, v2, e1, e2, hseg, hu⟩ := seg_of_jmatch hs b hr.2 hsafe.2 h hi
      exact ⟨pi, pj, u, v1, v2, e1.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inr y⟩),
        e2.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inr y⟩), hseg, Or.inr hu⟩
  | .rep a min max, hr, _, i, j, ⟨n, h1, h2, hc⟩, hi => by
    -- The body has no anchor: every round lies between the markers.
    simp only [Regex.repOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨ha, hfree⟩, _⟩, hmax⟩ := hr
    obtain ⟨as, ae, ap⟩ := of_anchorFree a hfree
    have key : ∀ n i, i ≤ cs.length → Chain (fun p q => JMatch cs a p q) n i j →
        ∃ u, Seg (markL cs) (i + 1) (j + 1) u ∧ Pow a.toRe.lang n u ∧ j ≤ cs.length := by
      intro n
      induction n with
      | zero =>
        intro i hi hc
        simp only [Chain] at hc
        subst hc
        exact ⟨[], Seg.nil (by rw [markL_length]; omega), rfl, hi⟩
      | succ n ih =>
        rintro i hi ⟨k, hk, hc⟩
        obtain ⟨pi, pk, u, _, _, ei, ek, s1, hu⟩ := seg_of_jmatch hs a ha ap hk hi
        have hpi : pi = 1 := ei.resolve_right (by simp [as])
        have hpk : pk = 1 := ek.resolve_right (by simp [ae])
        subst hpi; subst hpk
        obtain ⟨v, s2, hv, hj⟩ := ih k (jmatch_bound a hk hi) hc
        exact ⟨u ++ v, s1.append s2, ⟨u, v, rfl, hu, hv⟩, hj⟩
    obtain ⟨u, hseg, hu, hj⟩ := key n i hi hc
    exact ⟨1, 1, u, ⟨hi, by omega, by omega, by omega⟩, ⟨hj, by omega, by omega, by omega⟩, Or.inl rfl,
      Or.inl rfl, hseg, (rep_lang _ _ hmax _).mpr ⟨n, h1, h2, hu⟩⟩
  | .seq a b, hr, hsafe, i, j, ⟨k, h1, h2⟩, hi => by
    simp only [Regex.repOk, Bool.and_eq_true] at hr
    simp only [Regex.anchorsApart, Bool.and_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff] at hsafe
    obtain ⟨⟨sa, sb⟩, hab⟩ := hsafe
    have hk := jmatch_bound a h1 hi
    have hik := jmatch_le a h1
    have hkj := jmatch_le b h2
    have hj := jmatch_bound b h2 hk
    obtain ⟨pi, pk, u, vi, vk, ei, ek, s1, hu⟩ := seg_of_jmatch hs a hr.1 sa h1 hi
    obtain ⟨pk', pj, v, vk', vj, ek', ej, s2, hv⟩ := seg_of_jmatch hs b hr.2 sb h2 hk
    simp only [Regex.anchorAtStart, Regex.anchorAtEnd, Bool.or_eq_true, Bool.and_eq_true]
    rcases ek with rfl | ⟨rfl, la⟩ <;> rcases ek' with rfl | ⟨rfl, fb⟩
    · -- Between the markers on both sides.
      exact ⟨pi, pj, u ++ v, vi, vj, ei.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩),
        ej.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩), s1.append s2, ⟨u, v, rfl, hu, hv⟩⟩
    · -- `b` starts with `^` at 0: `a` matched nothing there.
      have hk0 := vk'.2.2.1 rfl
      subst hk0
      have hi0 : i = 0 := by omega
      subst hi0
      have na := nullable_of_jmatch a h1
      have la : a.anchorAtEnd = false := hab.resolve_right (by simp [fb])
      have hu' := lang_nil_of_jmatch a hr.1 h1 (Or.inr la)
      refine ⟨0, pj, v, vk', vj, Or.inr ⟨rfl, Or.inr ⟨na, fb⟩⟩,
        ej.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩), s2, ⟨[], v, rfl, hu', hv⟩⟩
    · -- `a` ends with `$` at the end: `b` matches nothing there.
      have hkn := vk.2.2.2 rfl
      subst hkn
      have hjn : j = cs.length := by omega
      subst hjn
      have nb := nullable_of_jmatch b h2
      have fb : b.anchorAtStart = false := hab.resolve_left (by simp [la])
      have hv' := lang_nil_of_jmatch b hr.2 h2 (Or.inl fb)
      refine ⟨pi, 2, u, vi, vk, ei.imp_right (fun ⟨x, y⟩ => ⟨x, Or.inl y⟩),
        Or.inr ⟨rfl, Or.inr ⟨nb, la⟩⟩, s1, ⟨u, [], by simp, hu, hv'⟩⟩
    · simp [la, fb] at hab

/-! ## From `anchorsSafe` -/

theorem minLen_of_nullable : ∀ (r : Regex), r.nullable = true → r.minLen = 0
  | .empty, _ | .start, _ | .finish, _ => rfl
  | .chars _, h => by simp [Regex.nullable] at h
  | .seq a b, h => by
    simp only [Regex.nullable, Bool.and_eq_true] at h
    simp [Regex.minLen, minLen_of_nullable a h.1, minLen_of_nullable b h.2]
  | .alt a b, h => by
    simp only [Regex.nullable, Bool.or_eq_true] at h
    simp only [Regex.minLen]
    rcases h with h | h
    · simp [minLen_of_nullable a h]
    · simp [minLen_of_nullable b h]
  | .rep a min _, h => by
    simp only [Regex.nullable, Bool.or_eq_true, beq_iff_eq] at h
    simp only [Regex.minLen]
    rcases h with h | h
    · simp [h]
    · simp [minLen_of_nullable a h]

theorem anchorsApart_of_isAtomAlt : ∀ (r : Regex), r.isAtomAlt = true → r.anchorsApart = true
  | .chars _, _ | .start, _ | .finish, _ => rfl
  | .alt a b, h => by
    simp only [Regex.isAtomAlt, Bool.and_eq_true] at h
    simp [Regex.anchorsApart, anchorsApart_of_isAtomAlt a h.1, anchorsApart_of_isAtomAlt b h.2]
  | .empty, h | .seq _ _, h | .rep _ _ _, h => by simp [Regex.isAtomAlt] at h

/-- The step of `anchorsSafe`'s scan of a sequence's items: (no two anchors without a character
between them so far, an item with anchors since the last item of positive length). -/
def safeStep (st : Bool × Bool) (i : Regex) : Bool × Bool :=
  if i.anchorFree then (st.1, st.2 && i.minLen == 0) else (st.1 && !st.2, true)

theorem anchorsSafe_eq (r : Regex) : r.anchorsSafe =
    (r.seqItems.all (fun i => i.anchorFree || i.isAtomAlt) &&
      (r.seqItems.foldl safeStep (true, false)).1) := rfl

theorem scanOk_item (r : Regex) (hr : (r.anchorFree || r.isAtomAlt) = true) (ok pend : Bool) :
    let st := [r].foldl safeStep (ok, pend)
    (st.1 = true → ok = true ∧ r.anchorsApart = true ∧ (pend = true → r.anchorAtStart = false)) ∧
    ((r.anchorAtEnd = true ∨ (r.nullable = true ∧ pend = true)) → st.2 = true) := by
  simp only [List.foldl_cons, List.foldl_nil, safeStep]
  by_cases hf : r.anchorFree = true
  · obtain ⟨h1, h2, h3⟩ := of_anchorFree r hf
    simp only [hf, ite_true, h1, h2, h3]
    constructor <;> intro h <;> simp_all [minLen_of_nullable]
  · simp only [hf, Bool.false_or] at hr
    simp only [hf, Bool.false_eq_true, ite_false, anchorsApart_of_isAtomAlt r hr]
    constructor <;> intro h <;> simp_all

theorem scanOk : ∀ (r : Regex), (r.seqItems.all fun i => i.anchorFree || i.isAtomAlt) = true →
    ∀ ok pend : Bool, let st := r.seqItems.foldl safeStep (ok, pend)
    (st.1 = true → ok = true ∧ r.anchorsApart = true ∧ (pend = true → r.anchorAtStart = false)) ∧
    ((r.anchorAtEnd = true ∨ (r.nullable = true ∧ pend = true)) → st.2 = true)
  | .seq a b, hall, ok, pend => by
    simp only [Regex.seqItems, List.all_append, Bool.and_eq_true] at hall
    simp only [Regex.seqItems, List.foldl_append]
    have ha := scanOk a hall.1 ok pend
    generalize a.seqItems.foldl safeStep (ok, pend) = st1 at ha ⊢
    obtain ⟨ok1, pend1⟩ := st1
    have hb := scanOk b hall.2 ok1 pend1
    generalize b.seqItems.foldl safeStep (ok1, pend1) = st2 at hb ⊢
    obtain ⟨ok2, pend2⟩ := st2
    simp only at ha hb ⊢
    simp only [Regex.anchorsApart, Regex.anchorAtStart, Regex.anchorAtEnd, Regex.nullable,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.or_eq_false_iff]
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨fun h2 => ?_, fun h => ?_⟩
    · obtain ⟨h1, sb, fb⟩ := hb1 h2
      obtain ⟨h0, sa, fa⟩ := ha1 h1
      refine ⟨h0, ⟨⟨sa, sb⟩, ?_⟩, fun hp => ⟨fa hp, ?_⟩⟩
      · cases hla : a.anchorAtEnd
        · exact Or.inl rfl
        · exact Or.inr (fb (ha2 (Or.inl hla)))
      · cases hna : a.nullable
        · exact Or.inl rfl
        · exact Or.inr (fb (ha2 (Or.inr ⟨hna, hp⟩)))
    · rcases h with (hl | ⟨hn, hl⟩) | ⟨⟨hna, hnb⟩, hp⟩
      · exact hb2 (Or.inl hl)
      · exact hb2 (Or.inr ⟨hn, ha2 (Or.inl hl)⟩)
      · exact hb2 (Or.inr ⟨hnb, ha2 (Or.inr ⟨hna, hp⟩)⟩)
  | .empty, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend
  | .chars _, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend
  | .alt _ _, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend
  | .rep _ _ _, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend
  | .start, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend
  | .finish, hall, ok, pend => scanOk_item _ (by simpa [Regex.seqItems] using hall) ok pend

theorem anchorsApart_of_anchorsSafe (r : Regex) (h : r.anchorsSafe = true) :
    r.anchorsApart = true := by
  rw [anchorsSafe_eq, Bool.and_eq_true] at h
  exact ((scanOk r h.1 true false).1 h.2).2.1

end FindBridge

/-! ## The bridge -/

open FindBridge

theorem jmatch_iff_findRe {cs : List Char} (hs : ∀ c ∈ cs, plainChar c = true) (r : Regex)
    (hr : r.repOk = true) (hsafe : r.anchorsApart = true) :
    (∃ i ≤ cs.length, ∃ j, JMatch cs r i j) ↔ (findRe r).lang (markL cs) := by
  simp only [findRe, Re.lang, reConcat, reAll, true_and, and_true]
  constructor
  · rintro ⟨i, hi, j, h⟩
    obtain ⟨pi, pj, u, -, -, -, -, ⟨-, -, d⟩, hu⟩ := seg_of_jmatch hs r hr hsafe h hi
    refine ⟨(markL cs).take (i + pi), u ++ (markL cs).drop (j + pj), ?_, u, _, rfl, hu⟩
    rw [← d, List.take_append_drop]
  · rintro ⟨x, y, hw, u, v, rfl, hu⟩
    have hseg : Seg (markL cs) x.length (x.length + u.length) u := by
      refine ⟨rfl, ?_, ?_⟩
      · have := congrArg List.length hw
        simp only [List.length_append] at this
        omega
      · rw [hw, List.drop_left, ← List.append_assoc,
          show x.length + u.length = (x ++ u).length by simp, List.drop_left]
    exact ⟨_, Nat.min_le_right _ _, _, jmatch_of_seg hs r hseg hu⟩

/-- `Regex.find` on a plain string, for a regex with simple repetitions (`repOk`) whose anchors are apart, is
membership of the marked string in `findRe`. -/
theorem find_iff_inRe_of_anchorsApart (r : Regex) (s : String) (hs : Plain s)
    (hrep : r.dropEmpty.repOk = true) (hsafe : r.dropEmpty.anchorsApart = true) :
    Regex.find r s = true ↔ InRe (mark s) (findRe r.dropEmpty).lang := by
  rw [find_iff_jmatch r s hs (repOk_of_dropEmpty r hrep)]
  simp only [← jmatch_dropEmpty s.toList r]
  unfold InRe
  rw [toList_mark]
  exact jmatch_iff_findRe hs _ hrep hsafe

/-- The bridge, under the condition the lowering `regexFindLowering` checks (`anchorsSafe`). -/
theorem find_iff_inRe (r : Regex) (s : String) (hs : Plain s)
    (hrep : r.dropEmpty.repOk = true) (hsafe : r.dropEmpty.anchorsSafe = true) :
    Regex.find r s = true ↔ InRe (mark s) (findRe r.dropEmpty).lang :=
  find_iff_inRe_of_anchorsApart r s hs hrep (anchorsApart_of_anchorsSafe _ hsafe)

/-! ## The tactic -/

section Tactic

open Lean Elab Tactic Meta

open Classical in
/-- `find_iff_inRe` as an equation of Booleans, for a literal regex `r` whose `findRe` is `R`. -/
theorem find_eq_decide {r : Regex} {R : Re} {s : String} (hs : Plain s)
    (hrep : r.dropEmpty.repOk = true) (hsafe : r.dropEmpty.anchorsSafe = true)
    (hR : findRe r.dropEmpty = R) :
    Regex.find r s = decide (InRe (mark s) R.lang) := by
  subst hR
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact find_iff_inRe r s hs hrep hsafe

/-- `decide_eq_true_eq` for any decision procedure, also one that instances do not find. -/
theorem decide_eq_true_any {p : Prop} {h : Decidable p} : (@decide p h = true) = p := by
  cases h <;> simp_all

theorem decide_eq_false_any {p : Prop} {h : Decidable p} : (@decide p h = false) = ¬ p := by
  cases h <;> simp_all

instance : DecidablePred Plain := fun s => inferInstanceAs (Decidable (∀ c ∈ s.toList, _))

/-- Proves `Plain s` from hypotheses, for rendered AS paths and numbers, and through `++`, `if`
and string literals. -/
syntax "plain_tac" : tactic
macro_rules
  | `(tactic| plain_tac) => `(tactic| first
    | with_reducible assumption
    | with_reducible exact LeanBatfish.AsPath.plain_render _
    | with_reducible exact LeanBatfish.Smt.plain_repr _
    | (with_reducible apply LeanBatfish.Smt.plain_append) <;> plain_tac
    | split <;> plain_tac
    | decide +kernel)

/-- The applications `Regex.find r s` in `e`, outside binders. -/
partial def collectFinds (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if e.isAppOfArity ``Regex.find 2 && !e.hasLooseBVars && !acc.contains e then
    acc.push e else acc
  match e with
  | .app f a => collectFinds a (collectFinds f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectFinds b (collectFinds t acc)
  | .letE _ t v b _ => collectFinds b (collectFinds v (collectFinds t acc))
  | .mdata _ b | .proj _ _ b => collectFinds b acc
  | _ => acc

/-- Rewrite every `Regex.find r s` of the goal and the hypotheses, for a literal regex `r`, into
`InRe (mark s) (findRe r.dropEmpty).lang` with `findRe r.dropEmpty` written out, by
`find_eq_decide`, and then the languages and markers into the operations `crush` lowers. The
side conditions are checked by `decide` in the kernel, `Plain s` by `plain_tac`. An application
whose side conditions fail is left alone. -/
elab "find_to_inRe" : tactic => do
  let types : Array Expr ← withMainContext do
    let mut ts := #[← getMainTarget]
    for d in ← getLCtx do
      unless d.isImplementationDetail do ts := ts.push d.type
    return ts
  let mut occs : Array Expr := #[]
  for t in types do
    occs := collectFinds (← instantiateMVars t) occs
  for e in occs do
    withMainContext do
    let r := e.appFn!.appArg!
    let s := e.appArg!
    let some re ← evalRegex' r | return
    let R := toExpr (findRe re.dropEmpty)
    let rS ← Term.exprToSyntax r
    let RS ← Term.exprToSyntax R
    let sS ← Term.exprToSyntax s
    evalTactic (← `(tactic| try (
      have hfind := LeanBatfish.Smt.find_eq_decide (r := $rS) (R := $RS) (s := $sS)
        (by plain_tac) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      simp only [hfind] at *
      clear hfind)))
  if occs.isEmpty then return
  evalTactic (← `(tactic| try simp only [LeanBatfish.Smt.decide_eq_true_any,
    LeanBatfish.Smt.decide_eq_false_any] at *))
  evalTactic (← `(tactic| try simp only [LeanBatfish.Smt.mark, LeanBatfish.Smt.startMarkStr,
    LeanBatfish.Smt.finishMarkStr, LeanBatfish.Smt.Re.lang] at *))

end Tactic

end LeanBatfish.Smt
