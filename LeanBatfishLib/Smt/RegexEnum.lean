import LeanBatfish
import LeanBatfishLib.Smt.Private
import LeanBatfishLib.Smt.AsPaths

/-!
# Finite regexes, enumerated

A regex without repetition or anchors matches finitely many strings. `Regex.enum` lists them
(a superset: a class may contribute characters it does not hold), and `ends_enum` proves the
list sound for Batfish's matcher (`Regex.ends`): every match is in it. For an anchored regex
`^X$` and a plain string, `find_anchored` gives `s ∈ enum X`, so a property of every string
of `enum X`, checked by evaluation, holds of `s`.
-/

namespace LeanBatfish.Regex

open LeanBatfish.Smt

theorem mem_insertSorted (y x : Nat) :
    ∀ xs : List Nat, x ∈ (private% LeanBatfish.Regex.insertSorted) xs y ↔ x = y ∨ x ∈ xs
  | [] => by private_unfold LeanBatfish.Regex.insertSorted; simp
  | z :: zs => by
    have ih := mem_insertSorted y x zs
    private_unfold LeanBatfish.Regex.insertSorted
    by_cases h1 : y < z
    · simp [h1]
    · by_cases h2 : (y == z) = true
      · simp only [beq_iff_eq] at h2; subst h2; simp
      · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        rw [ih]
        constructor
        · rintro (h | h | h) <;> simp [h]
        · rintro (h | h | h) <;> simp [h]

theorem union_eq (xs ys : List Nat) :
    (private% LeanBatfish.Regex.union) xs ys =
      ys.foldl (private% LeanBatfish.Regex.insertSorted) xs := rfl

theorem mem_union (x : Nat) (xs ys : List Nat) :
    x ∈ (private% LeanBatfish.Regex.union) xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  rw [union_eq]
  induction ys generalizing xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem mem_foldl_union (f : Nat → List Nat) (j : Nat) :
    ∀ (ks acc : List Nat), j ∈ ks.foldl (fun acc k => (private% LeanBatfish.Regex.union) acc (f k)) acc ↔
      j ∈ acc ∨ ∃ k ∈ ks, j ∈ f k
  | [], acc => by simp
  | k :: ks, acc => by
    rw [List.foldl_cons, mem_foldl_union f j ks, mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

/-! ## Enumeration -/

/-- The characters of a class that is not negated (and possibly more), from its ranges. -/
def _root_.LeanBatfish.CharClass.members (c : CharClass) : Option (List Char) :=
  if c.negated then none else
    some (c.ranges.toList.flatMap fun (lo, hi) =>
      (List.range (hi.toNat + 1 - lo.toNat)).map fun k => Char.ofNat (lo.toNat + k))

theorem _root_.LeanBatfish.CharClass.mem_members {c : CharClass} {l : List Char} (hl : c.members = some l) {ch : Char}
    (hc : c.contains ch = true) : ch ∈ l := by
  unfold CharClass.members at hl
  split at hl
  · cases hl
  · rename_i hneg
    simp only [Option.some.injEq] at hl
    subst hl
    simp only [CharClass.contains, hneg, Bool.bne_false, Array.any_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨lo, hi⟩, hmem, hlo, hhi⟩ := hc
    simp only [Char.le_def, UInt32.le_iff_toNat_le] at hlo hhi
    simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.exists]
    refine ⟨lo, hi, Array.mem_toList_iff.mpr hmem, ch.toNat - lo.toNat, ?_, ?_⟩
    · simp only [Char.toNat] at *; omega
    · rw [show lo.toNat + (ch.toNat - lo.toNat) = ch.toNat by simp only [Char.toNat] at *; omega]
      exact Char.ofNat_toNat ch

/-- The strings a regex without repetition or anchors matches, as lists of characters (and
possibly more); `none` for other regexes. -/
def enum : Regex → Option (List (List Char))
  | .empty => some [[]]
  | .chars c => c.members.map (·.map ([·]))
  | .seq a b => do
    let la ← enum a
    let lb ← enum b
    pure (la.flatMap fun x => lb.map (x ++ ·))
  | .alt a b => do
    let la ← enum a
    let lb ← enum b
    pure (la ++ lb)
  | _ => none

/-- Every match of a regex without repetition or anchors is one of its enumerated strings. -/
theorem ends_enum (cs : Array Char) :
    ∀ (r : Regex) (L : List (List Char)) (i j : Nat), enum r = some L → j ∈ ends cs r i →
      i ≤ j ∧ (cs.toList.drop i).take (j - i) ∈ L
  | .empty, L, i, j, hL, hj => by
    simp only [enum, Option.some.injEq] at hL; subst hL
    simp only [ends, List.mem_singleton] at hj; subst hj
    simp
  | .chars c, L, i, j, hL, hj => by
    simp only [enum, Option.map_eq_some_iff] at hL
    obtain ⟨l, hl, rfl⟩ := hL
    simp only [ends] at hj
    split at hj
    · rename_i hi
      split at hj
      · rename_i hc
        simp only [List.mem_singleton] at hj; subst hj
        refine ⟨by omega, ?_⟩
        have hlen : i < cs.toList.length := by simpa using hi
        rw [show i + 1 - i = 1 by omega, List.drop_eq_getElem_cons hlen]
        simp only [List.take_succ_cons, List.take_zero, List.mem_map]
        exact ⟨_, CharClass.mem_members hl (by simpa using hc), rfl⟩
      · cases hj
    · cases hj
  | .seq a b, L, i, j, hL, hj => by
    simp only [enum, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hL
    obtain ⟨la, ha, lb, hb, rfl⟩ := hL
    simp only [ends] at hj
    rw [mem_foldl_union] at hj
    rcases hj with hj | ⟨k, hk, hj⟩
    · cases hj
    obtain ⟨hik, hka⟩ := ends_enum cs a la i k ha hk
    obtain ⟨hkj, hkb⟩ := ends_enum cs b lb k j hb hj
    refine ⟨by omega, ?_⟩
    rw [show j - i = (k - i) + (j - k) by omega, List.take_add, List.drop_drop,
      show i + (k - i) = k by omega]
    exact List.mem_flatMap.mpr ⟨_, hka, List.mem_map.mpr ⟨_, hkb, rfl⟩⟩
  | .alt a b, L, i, j, hL, hj => by
    simp only [enum, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hL
    obtain ⟨la, ha, lb, hb, rfl⟩ := hL
    simp only [ends] at hj
    rw [mem_union] at hj
    rcases hj with hj | hj
    · obtain ⟨h1, h2⟩ := ends_enum cs a la i j ha hj
      exact ⟨h1, List.mem_append_left _ h2⟩
    · obtain ⟨h1, h2⟩ := ends_enum cs b lb i j hb hj
      exact ⟨h1, List.mem_append_right _ h2⟩
  | .rep _ _ _, L, _, _, hL, _ => by simp [enum] at hL
  | .start, L, _, _, hL, _ => by simp [enum] at hL
  | .finish, L, _, _, hL, _ => by simp [enum] at hL

/-! ## Anchored regexes on plain strings -/

theorem not_lineTerminator {c : Char} (h : plainChar c = true) :
    (private% LeanBatfish.Regex.isLineTerminator) c = false := by
  private_unfold LeanBatfish.Regex.isLineTerminator
  simp only [plainChar, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨⟨⟨h.1.1.1.1.2, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- A plain string that `^X$` finds is one of `enum X`. -/
theorem find_anchored {X : Regex} {L : List (List Char)} (hX : enum X = some L) {s : String}
    (hp : Plain s) (h : find ((Regex.start.seq X).seq Regex.finish) s = true) : s.toList ∈ L := by
  simp only [find, List.any_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ne_eq] at h
  obtain ⟨i, _, hne⟩ := h
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
  simp only [ends] at hj
  rw [mem_foldl_union] at hj
  rcases hj with hj | ⟨k, hk, hj⟩
  · cases hj
  rw [mem_foldl_union] at hk
  rcases hk with hk | ⟨m, hm, hk⟩
  · cases hk
  split at hm
  · rename_i hi
    simp only [List.mem_singleton] at hm
    subst hm
    simp only [beq_iff_eq] at hi
    subst hi
    obtain ⟨_, hkX⟩ := ends_enum _ X L 0 k hX hk
    simp only [List.drop_zero, Nat.sub_zero] at hkX
    -- `$` matches only at the end of a plain string.
    have hplain : ∀ (x : Nat) (hx : x < s.toList.toArray.size), plainChar s.toList.toArray[x] = true :=
      fun x hx => hp _ (by simp)
    split at hj
    · rename_i hk'
      simp only [beq_iff_eq] at hk'
      rw [hk'] at hkX
      simpa using hkX
    · split at hj
      · rename_i hk1
        rw [not_lineTerminator (hplain k (by omega)), Bool.false_and] at hj
        simp at hj
      · split at hj
        · rename_i _ hk2
          split at hj
          · rename_i hcr
            simp only [Bool.and_eq_true, beq_iff_eq] at hcr
            have := hplain k (by omega)
            rw [hcr.1] at this
            simp [plainChar] at this
          · cases hj
        · cases hj
  · cases hm

end LeanBatfish.Regex

namespace LeanBatfish.AsPath

open LeanBatfish.Smt

/-! ## The loop check, decided on the rendering -/

def delimL (c : Char) : Bool := c == ' ' || c == ',' || c == '{' || c == '(' || c == '['
def delimR (c : Char) : Bool := c == ' ' || c == ',' || c == '}' || c == ')' || c == ']'

/-- `t` occurs in `w` between delimiters (or the ends); `prev` is the character before `w`. -/
def occ (t : List Char) : Option Char → List Char → Bool
  | prev, w =>
    (t.isPrefixOf w && prev.all delimL && ((w.drop t.length).head?).all delimR) ||
      match w with
      | [] => false
      | c :: w' => occ t (some c) w'

/-- `t` occurs in `s` between delimiters. -/
def delimOcc (s t : String) : Bool := occ t.toList none s.toList

theorem occ_of_split (t q : List Char) (hq : (q.head?).all delimR = true) :
    ∀ (p : List Char) (prev : Option Char),
      (p = [] ∧ prev.all delimL = true) ∨ (∃ p' c, p = p' ++ [c] ∧ delimL c = true) →
      occ t prev (p ++ t ++ q) = true
  | [], prev, h => by
    have hp : prev.all delimL = true := by
      rcases h with ⟨_, h⟩ | ⟨p', c, h, _⟩
      · exact h
      · simp at h
    unfold occ
    simp [hp, hq, List.isPrefixOf_iff_prefix]
  | c :: p, prev, h => by
    unfold occ
    simp only [List.cons_append, Bool.or_eq_true]
    refine Or.inr (occ_of_split t q hq p (some c) ?_)
    rcases h with ⟨h, _⟩ | ⟨p', d, h, hd⟩
    · cases h
    · cases p with
      | nil =>
        cases p' with
        | nil => simp at h; subst h; exact Or.inl ⟨rfl, by simpa using hd⟩
        | cons _ _ => simp at h
      | cons e p =>
        cases p' with
        | nil => simp at h
        | cons f p' =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨p', d, h.2, hd⟩

theorem delimOcc_of_containsAs {p : AsPath} {a : Nat} (h : Bgp.AsPath.containsAs p a = true) :
    delimOcc p.render (toString a) = true := by
  obtain ⟨pre, post, he, hpre, hpost⟩ := render_of_containsAs h
  unfold delimOcc
  rw [he, String.toList_append, String.toList_append]
  apply occ_of_split
  · rcases hpost with rfl | ⟨q, rfl | rfl | rfl | rfl | rfl⟩ <;> simp [delimR]
  · rcases hpre with rfl | ⟨q, rfl | rfl | rfl | rfl | rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inr ⟨q.toList, ' ', by simp, by decide⟩
    · exact Or.inr ⟨q.toList, ',', by simp, by decide⟩
    · exact Or.inr ⟨q.toList, '{', by simp, by decide⟩
    · exact Or.inr ⟨q.toList, '(', by simp, by decide⟩
    · exact Or.inr ⟨q.toList, '[', by simp, by decide⟩

end LeanBatfish.AsPath

namespace LeanBatfish.Regex

open LeanBatfish.Smt

/-! ## Valuations of the atoms of a string -/

/-- `^X$`, as the interfaces write it. -/
def anchored (X : Regex) : Regex := (Regex.start.seq X).seq Regex.finish

/-- The values `f` takes on the strings of `enum X` are among `V`. -/
def valuationsIn (X : Regex) (f : String → List Bool) (V : List (List Bool)) : Bool :=
  match enum X with
  | some L => L.all fun w => V.contains (f (String.ofList w))
  | none => false

theorem valuation_mem {X : Regex} {f : String → List Bool} {V : List (List Bool)}
    (hV : valuationsIn X f V = true) {s : String} (hp : Plain s)
    (h : find (anchored X) s = true) : f s ∈ V := by
  unfold valuationsIn at hV
  split at hV
  · rename_i L hL
    have hs := find_anchored hL hp h
    have := List.all_eq_true.mp hV _ hs
    simpa using this
  · cases hV

end LeanBatfish.Regex
