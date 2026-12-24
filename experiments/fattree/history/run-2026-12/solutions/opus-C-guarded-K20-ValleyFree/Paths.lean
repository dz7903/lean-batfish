import experiments.fattree.runs.trial.Iface
import LeanBatfishLib.Smt.FindBridge

/-!
# From the interfaces' regexes to valley-free paths

The interfaces describe AS paths by repetition-free regexes on their rendering. Such a regex has
a finite language (`words`), and a rendering it finds, anchored at both ends, is one of its
words (`mem_words_of_find`). A rendering determines the path when it parses as AS numbers
separated by spaces (`toList_of_parse`). The words of each interface's regex parse into paths
whose tiers climb then descend, checked by computation (`vfWords`).
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Smt.FindBridge

/-! ## The words of a repetition-free regex -/

/-- The characters of a class that is not negated. -/
def ccChars (c : CharClass) : List Char :=
  if c.negated then [] else c.ranges.toList.flatMap fun (lo, hi) =>
    (List.range (hi.toNat + 1 - lo.toNat)).map fun k => Char.ofNat (lo.toNat + k)

theorem mem_ccChars {c : CharClass} {ch : Char} (hn : c.negated = false)
    (h : c.contains ch = true) : ch ∈ ccChars c := by
  have h' : (c.ranges.any fun a => decide (a.1 ≤ ch) && decide (ch ≤ a.2)) = true := by
    simpa [CharClass.contains, hn] using h
  obtain ⟨k, hk, hkk⟩ := Array.any_eq_true.mp h'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkk
  obtain ⟨hlo, hhi⟩ := hkk
  simp only [ccChars, hn, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map,
    List.mem_range]
  refine ⟨c.ranges[k], Array.mem_toList_iff.mpr (Array.getElem_mem hk), ch.toNat - c.ranges[k].1.toNat, ?_, ?_⟩
  · rw [char_le_iff] at hlo hhi; omega
  · rw [char_le_iff] at hlo
    rw [show c.ranges[k].1.toNat + (ch.toNat - c.ranges[k].1.toNat) = ch.toNat by omega]
    exact Char.ofNat_toNat ch

/-- No negated class. -/
def noNeg : Regex → Bool
  | .chars c => !c.negated
  | .seq a b | .alt a b => noNeg a && noNeg b
  | _ => true

/-- The words of a repetition-free regex; the anchors stand for the empty word. -/
def words : Regex → List (List Char)
  | .empty | .start | .finish => [[]]
  | .chars c => (ccChars c).map ([·])
  | .seq a b => (words a).flatMap fun u => (words b).map (u ++ ·)
  | .alt a b => words a ++ words b
  | .rep .. => []

theorem jmatch_words {cs : List Char} : ∀ (r : Regex) (i j : Nat), noNeg r = true →
    JMatch cs r i j → i ≤ j ∧ (cs.drop i).take (j - i) ∈ words r
  | .empty, i, j, _, h => by
    simp only [JMatch] at h; subst h; simp [words]
  | .start, i, j, _, h => by
    simp only [JMatch] at h; obtain ⟨_, rfl⟩ := h; simp [words]
  | .finish, i, j, _, h => by
    simp only [JMatch] at h; obtain ⟨_, rfl⟩ := h; simp [words]
  | .rep .., _, _, _, h => by simp [JMatch] at h
  | .chars c, i, j, hn, h => by
    simp only [JMatch] at h
    obtain ⟨hi, hc, rfl⟩ := h
    refine ⟨by omega, ?_⟩
    simp only [Nat.add_sub_cancel_left, words, List.mem_map]
    refine ⟨cs[i], mem_ccChars (by simpa [noNeg] using hn) hc, ?_⟩
    rw [List.drop_eq_getElem_cons hi]; rfl
  | .alt a b, i, j, hn, h => by
    simp only [noNeg, Bool.and_eq_true] at hn
    simp only [JMatch] at h
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := jmatch_words a i j hn.1 h
      exact ⟨h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := jmatch_words b i j hn.2 h
      exact ⟨h1, List.mem_append_right _ h2⟩
  | .seq a b, i, j, hn, h => by
    simp only [noNeg, Bool.and_eq_true] at hn
    simp only [JMatch] at h
    obtain ⟨k, ha, hb⟩ := h
    obtain ⟨h1, h2⟩ := jmatch_words a i k hn.1 ha
    obtain ⟨h3, h4⟩ := jmatch_words b k j hn.2 hb
    refine ⟨by omega, ?_⟩
    have : (cs.drop i).take (j - i) = (cs.drop i).take (k - i) ++ (cs.drop k).take (j - k) := by
      rw [show j - i = (k - i) + (j - k) by omega, List.take_add, List.drop_drop]
      congr 3; omega
    rw [this]
    simp only [words, List.mem_flatMap, List.mem_map]
    exact ⟨_, h2, _, h4, rfl⟩

/-- The leftmost atom, after empty words, is `^`. -/
def anchoredLeft : Regex → Bool
  | .start => true
  | .seq .empty b => anchoredLeft b
  | .seq a _ => anchoredLeft a
  | _ => false

theorem jmatch_left {cs : List Char} : ∀ (r : Regex) (i j : Nat), anchoredLeft r = true →
    JMatch cs r i j → i = 0
  | .start, i, j, _, h => by simp only [JMatch] at h; exact h.1
  | .seq .empty b, i, j, ha, h => by
    simp only [JMatch] at h
    obtain ⟨k, h1, h2⟩ := h
    subst h1
    exact jmatch_left b k j (by simpa [anchoredLeft] using ha) h2
  | .seq (.chars c) _, i, j, ha, h => by
    simp only [anchoredLeft, Bool.false_eq_true] at ha
  | .seq (.seq a a') _, i, j, ha, h => by
    simp only [JMatch] at h
    obtain ⟨k, h1, _⟩ := h
    exact jmatch_left (.seq a a') i k (by simpa [anchoredLeft] using ha) h1
  | .seq (.alt a a') _, i, j, ha, h => by simp [anchoredLeft] at ha
  | .seq (.rep ..) _, i, j, ha, h => by simp [anchoredLeft] at ha
  | .seq .start _, i, j, ha, h => by
    simp only [JMatch] at h
    obtain ⟨k, h1, _⟩ := h
    exact h1.1
  | .seq .finish _, i, j, ha, h => by simp [anchoredLeft] at ha
  | .empty, _, _, ha, _ => by simp [anchoredLeft] at ha
  | .chars _, _, _, ha, _ => by simp [anchoredLeft] at ha
  | .alt _ _, _, _, ha, _ => by simp [anchoredLeft] at ha
  | .rep .., _, _, ha, _ => by simp [anchoredLeft] at ha
  | .finish, _, _, ha, _ => by simp [anchoredLeft] at ha

/-- The regex ends with `$`. -/
def anchoredRight : Regex → Bool
  | .seq _ .finish => true
  | _ => false

theorem jmatch_right {cs : List Char} {r : Regex} {i j : Nat} (ha : anchoredRight r = true)
    (h : JMatch cs r i j) : j = cs.length := by
  match r, ha with
  | .seq _ .finish, _ =>
    simp only [JMatch] at h
    obtain ⟨k, _, h2, rfl⟩ := h
    exact h2

/-- A rendering that a regex anchored at both ends finds is one of its words. -/
theorem mem_words_of_find {r : Regex} {s : String} (hs : Plain s)
    (hr : (r.repFree && noNeg r && anchoredLeft r && anchoredRight r) = true)
    (h : Regex.find r s = true) : s.toList ∈ words r := by
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hrf, hn⟩, hl⟩, hrt⟩ := hr
  obtain ⟨i, _, j, hm⟩ := (find_iff_jmatch r s hs hrf).mp h
  have hi := jmatch_left r i j hl hm
  have hj := jmatch_right hrt hm
  have hw := (jmatch_words r i j hn hm).2
  subst hi hj
  simpa using hw

/-! ## Parsing a rendering -/

/-- A token that is the decimal string of a number. -/
def tokNat (w : List Char) : Option Nat :=
  let n := w.foldl (fun n c => 10 * n + (c.toNat - 48)) 0
  if (toString n).toList = w then some n else none

theorem tokNat_eq {w : List Char} {n : Nat} (h : tokNat w = some n) : w = (toString n).toList := by
  dsimp only [tokNat] at h
  split at h
  · rename_i hw; cases h; exact hw.symm
  · cases h

/-- A rendering read as AS numbers separated by spaces. -/
def parsePath (cs : List Char) : Option (List Nat) :=
  if cs.isEmpty then some [] else (cs.splitOn ' ').mapM tokNat

/-- A string without spaces. -/
def NoSp (s : String) : Prop := ∀ c ∈ s.toList, c ≠ ' '

theorem isDigit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have h' : c ∈ (Nat.repr n).toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro c hc he
  subst he
  have := isDigit_of_mem_repr hc
  revert this; decide

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem noSp_lit (s : String) (h : s.toList.all (· != ' ') = true) : NoSp s := by
  intro c hc he
  subst he
  have := List.all_eq_true.mp h _ hc
  simp at this

theorem noSp_intercalate {sep : String} (hsep : NoSp sep) :
    ∀ {l : List String}, (∀ x ∈ l, NoSp x) → NoSp (sep.intercalate l)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact noSp_append (noSp_append (h x (by simp)) hsep)
      (noSp_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem noSp_asSet (s : AsSet) : NoSp s.toString := by
  have hb : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate (noSp_lit _ (by decide)) (by
      intro x hx
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
      exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hb
  · exact noSp_append (noSp_append (noSp_lit _ (by decide)) hb) (noSp_lit _ (by decide))
  · exact noSp_append (noSp_append (noSp_lit _ (by decide)) hb) (noSp_lit _ (by decide))
  · exact noSp_append (noSp_append (noSp_lit _ (by decide)) hb) (noSp_lit _ (by decide))

theorem not_digit_head {b : String} {n : Nat} (o : Char) (ho : o.isDigit = false)
    (h : (String.singleton o ++ b).toList = (toString n).toList) : False := by
  have hm : o ∈ (toString n).toList := by rw [← h]; simp
  rw [isDigit_of_mem_repr hm] at ho
  cases ho

theorem no_digit {o : Char} {l : List Char} {n : Nat} (ho : o.isDigit = false)
    (h : o :: l = Nat.toDigits 10 n) : False := by
  have hm : o ∈ Nat.toDigits 10 n := by rw [← h]; exact List.mem_cons_self
  rw [Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm] at ho
  cases ho

theorem asSet_eq_single {s : AsSet} {n : Nat} (h : s.toString.toList = (toString n).toList) :
    s = AsSet.single n := by
  obtain ⟨asns, conf⟩ := s
  by_cases hs : conf = false ∧ asns.size = 1
  · obtain ⟨rfl, hsz⟩ := hs
    obtain ⟨m, hm⟩ : ∃ m, asns = #[m] := by
      rcases asns with ⟨l⟩
      match l, hsz with
      | [m], _ => exact ⟨m, rfl⟩
    subst hm
    simp only [AsSet.toString, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_cons, List.map_nil,
      String.intercalate_singleton] at h
    have hmn : m = n := Nat.repr_injective (String.toList_inj.mp h)
    subst hmn; rfl
  · exfalso
    unfold AsSet.toString at h
    split at h
    · rename_i hc hz; exact hs ⟨hc, hz⟩
    all_goals simp [Nat.toList_repr] at h
    all_goals exact no_digit (by decide) h

theorem mapM_tokNat : ∀ (ss : List AsSet) (ns : List Nat),
    (ss.map fun s => s.toString.toList).mapM tokNat = some ns → ss = ns.map AsSet.single
  | [], ns, h => by simp at h; subst h; rfl
  | s :: ss, ns, h => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨n, hn, ns', hns', rfl⟩ := h
    rw [List.map_cons, asSet_eq_single (tokNat_eq hn), mapM_tokNat ss ns' hns']

/-- A rendering that parses determines the path. -/
theorem toList_of_parse {p : AsPath} {ns : List Nat} (h : parsePath p.render.toList = some ns) :
    p.toList = ns.map AsSet.single := by
  by_cases hp : p = #[]
  · subst hp
    simp [parsePath, AsPath.render] at h
    subst h; rfl
  · have hne : p.render ≠ "" := fun he => hp ((AsPath.render_eq_empty_iff p).mp he)
    have hcs : p.render.toList.isEmpty = false := by
      cases hc : p.render.toList with
      | nil => exact absurd (String.toList_eq_nil_iff.mp hc) hne
      | cons _ _ => rfl
    simp only [parsePath, hcs, Bool.false_eq_true, ↓reduceIte] at h
    have hr : p.render.toList = [' '].intercalate (p.toList.map fun s => s.toString.toList) := by
      simp [AsPath.render, String.toList_intercalate, List.map_map, Function.comp_def]
    rw [hr, List.splitOn_intercalate] at h
    · exact mapM_tokNat _ _ h
    · intro l hl
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
      exact fun hm => noSp_asSet s ' ' hm rfl
    · intro he
      apply hp
      simpa using he

end FatTree.Guarded.K20.Sol
