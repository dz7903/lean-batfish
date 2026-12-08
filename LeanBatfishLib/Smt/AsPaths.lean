import LeanBatfish

/-!
# AS paths by their rendering

Policies match AS paths with regexes on Batfish's rendering of the path
(`AsPath.render`, e.g. `4200100000 4200000100 4200000200`), and the interfaces of the proofs
describe paths the same way. These lemmas say what BGP does to the rendering: prepending an
AS (`render_prepend`), and when a path is empty (`render_eq_empty_iff`). The loop check
(`containsAs`) is linked to the rendering by `render_of_containsAs`: an AS on the path is
written in the rendering between delimiters. The solver then reasons about the rendering as a
string.
-/

namespace LeanBatfish.Smt

/-- A character that is neither a line terminator (where Java's `$` also matches) nor one of the
two markers the regex lowering puts around a string. -/
def plainChar (c : Char) : Bool :=
  !(c == '\x02' || c == '\x03' || c == '\n' || c == '\r' || c == '\x85' || c == '\u2028' ||
    c == '\u2029')

/-- A string of plain characters. Rendered AS paths are plain (`AsPath.plain_render`), and on
plain strings the regex lowering is exact. -/
def Plain (s : String) : Prop := ∀ c ∈ s.toList, plainChar c = true

theorem plain_append {a b : String} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem plain_intercalate {sep : String} (hsep : Plain sep) :
    ∀ {l : List String}, (∀ x ∈ l, Plain x) → Plain (sep.intercalate l)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact plain_append (plain_append (h x (by simp)) hsep)
      (plain_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem plain_repr (n : Nat) : Plain n.repr := by
  intro c hc
  rw [Nat.toList_repr] at hc
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h1, h2⟩ := hd
  have h1' : 48 ≤ c.toNat := h1
  have h2' : c.toNat ≤ 57 := h2
  simp only [plainChar, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro he <;> subst he <;> simp_all

end LeanBatfish.Smt

namespace LeanBatfish

open LeanBatfish.Smt

theorem String.intercalate_split {sep x : String} :
    ∀ {l : List String}, x ∈ l → ∃ pre post, sep.intercalate l = pre ++ x ++ post ∧
      (pre = "" ∨ ∃ q, pre = q ++ sep) ∧ (post = "" ∨ ∃ q, post = sep ++ q)
  | [], h => absurd h (List.not_mem_nil)
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | h
    · cases ys with
      | nil => exact ⟨"", "", by simp, Or.inl rfl, Or.inl rfl⟩
      | cons z zs =>
        refine ⟨"", sep ++ sep.intercalate (z :: zs), ?_, Or.inl rfl, Or.inr ⟨_, rfl⟩⟩
        simp [String.append_assoc]
    · obtain ⟨pre, post, he, hpre, hpost⟩ := String.intercalate_split h
      have hys : ys ≠ [] := List.ne_nil_of_mem h
      refine ⟨y ++ sep ++ pre, post, ?_, Or.inr ?_, hpost⟩
      · rw [String.intercalate_cons_of_ne_nil hys, he]
        simp [String.append_assoc]
      · rcases hpre with rfl | ⟨q, rfl⟩
        · exact ⟨y, by simp⟩
        · exact ⟨y ++ sep ++ q, by simp [String.append_assoc]⟩

namespace AsSet

@[simp] theorem toString_eq (s : AsSet) : toString s = s.toString := rfl

theorem toString_single (a : Nat) : (AsSet.single a).toString = toString a := by
  simp [AsSet.single, AsSet.toString]

theorem toString_ne_empty (s : AsSet) : s.toString ≠ "" := by
  unfold AsSet.toString
  split
  · rename_i h
    obtain ⟨l⟩ := s
    obtain ⟨l⟩ := l
    match l, h with
    | [a], _ => simp [Nat.repr_ne_empty]
  all_goals simp

end AsSet

namespace AsPath

theorem render_eq_empty_iff (p : AsPath) : p.render = "" ↔ p = #[] := by
  obtain ⟨l⟩ := p
  cases l with
  | nil => simp [render]
  | cons s l =>
    simp only [render, AsSet.toString_eq, List.map_cons, Array.mk.injEq, reduceCtorEq, iff_false]
    cases l with
    | nil => simpa using AsSet.toString_ne_empty s
    | cons t l =>
      simp only [List.map_cons, String.intercalate_cons_cons]
      intro h
      simp only [String.append_eq_empty_iff] at h
      exact AsSet.toString_ne_empty s h.1.1

theorem render_prepend (a : Nat) (p : AsPath) :
    render (#[AsSet.single a] ++ p) =
      if p.render = "" then toString a else toString a ++ " " ++ p.render := by
  obtain ⟨l⟩ := p
  cases l with
  | nil => simp [render, AsSet.toString_single]
  | cons s l =>
    have : render ⟨s :: l⟩ ≠ "" := by rw [ne_eq, render_eq_empty_iff]; simp
    simp only [this, ↓reduceIte]
    simp [render, AsSet.toString_single, String.intercalate_cons_cons]

/-- A path with an AS in front does not render as the empty string. -/
theorem render_prepend_ne (a : Nat) (p : AsPath) : render (#[AsSet.single a] ++ p) ≠ "" := by
  rw [ne_eq, render_eq_empty_iff]
  intro h
  have := congrArg Array.size h
  simp at this

/-- Two ASes in front: the rendering of the first, a space, and the rendering of the rest, which
is not empty. Without this, each further AS in front would nest another case on whether the
rest renders as the empty string. -/
theorem render_prepend_prepend (a b : Nat) (p : AsPath) :
    render (#[AsSet.single a] ++ (#[AsSet.single b] ++ p)) =
      toString a ++ " " ++ render (#[AsSet.single b] ++ p) := by
  rw [render_prepend, if_neg (render_prepend_ne b p)]

/-- The empty path has no AS. -/
theorem length_nil : AsPath.length #[] = 0 := rfl

/-- Prepending an AS makes the path one longer. -/
theorem length_prepend (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append, Nat.add_comm]

theorem containsAs_prepend (a b : Nat) (p : AsPath) :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ p) b = (decide (a = b) || Bgp.AsPath.containsAs p b) := by
  simp [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single, eq_comm]

/-- A string ends with a character that delimits AS numbers in a rendered path. -/
def EndsDelim (s : String) : Prop :=
  ∃ q, s = q ++ " " ∨ s = q ++ "," ∨ s = q ++ "{" ∨ s = q ++ "(" ∨ s = q ++ "["

/-- A string starts with a character that delimits AS numbers in a rendered path. -/
def StartsDelim (s : String) : Prop :=
  ∃ q, s = " " ++ q ∨ s = "," ++ q ∨ s = "}" ++ q ∨ s = ")" ++ q ∨ s = "]" ++ q

theorem render_of_containsAs {p : AsPath} {a : Nat} (h : Bgp.AsPath.containsAs p a = true) :
    ∃ pre post, p.render = pre ++ toString a ++ post ∧ (pre = "" ∨ EndsDelim pre) ∧
      (post = "" ∨ StartsDelim post) := by
  -- The segment holding `a`, and `a`'s place in it.
  obtain ⟨seg, hseg, ha⟩ : ∃ seg ∈ p.toList, a ∈ seg.asns := by
    simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true',
      Array.contains_iff_mem] at h
    obtain ⟨seg, hseg, ha⟩ := h
    exact ⟨seg, Array.mem_toList_iff.mpr hseg, ha⟩
  obtain ⟨preB, postB, hB, hpreB, hpostB⟩ := String.intercalate_split (sep := ",")
    (List.mem_map_of_mem (f := toString) (Array.mem_toList_iff.mpr ha))
  obtain ⟨preR, postR, hR, hpreR, hpostR⟩ := String.intercalate_split (sep := " ")
    (List.mem_map_of_mem (f := toString) hseg)
  -- The segment as written: its body, bare or between brackets.
  obtain ⟨l, r, hsegStr, hl, hr⟩ : ∃ l r, seg.toString = l ++ (preB ++ toString a ++ postB) ++ r ∧
      (l = "" ∨ l = "{" ∨ l = "(" ∨ l = "[") ∧ (r = "" ∨ r = "}" ∨ r = ")" ∨ r = "]") := by
    unfold AsSet.toString
    rw [← hB]
    split
    · exact ⟨"", "", by simp, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨"{", "}", rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    · exact ⟨"(", ")", rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨"[", "]", rfl, Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inr rfl))⟩
  refine ⟨preR ++ l ++ preB, postB ++ r ++ postR, ?_, ?_, ?_⟩
  · simp only [render]
    rw [hR, AsSet.toString_eq, hsegStr]
    simp [String.append_assoc]
  · -- What comes before `a` ends with a delimiter, unless it is empty.
    rcases hpreB with rfl | ⟨q, rfl⟩
    · rcases hl with rfl | rfl | rfl | rfl
      · rcases hpreR with rfl | ⟨q, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨q, Or.inl (by simp)⟩
      · exact Or.inr ⟨preR, Or.inr (Or.inr (Or.inl (by simp)))⟩
      · exact Or.inr ⟨preR, Or.inr (Or.inr (Or.inr (Or.inl (by simp))))⟩
      · exact Or.inr ⟨preR, Or.inr (Or.inr (Or.inr (Or.inr (by simp))))⟩
    · exact Or.inr ⟨preR ++ l ++ q, Or.inr (Or.inl (by simp [String.append_assoc]))⟩
  · -- What comes after `a` starts with a delimiter, unless it is empty.
    rcases hpostB with rfl | ⟨q, rfl⟩
    · rcases hr with rfl | rfl | rfl | rfl
      · rcases hpostR with rfl | ⟨q, rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨q, Or.inl (by simp)⟩
      · exact Or.inr ⟨postR, Or.inr (Or.inr (Or.inl (by simp)))⟩
      · exact Or.inr ⟨postR, Or.inr (Or.inr (Or.inr (Or.inl (by simp))))⟩
      · exact Or.inr ⟨postR, Or.inr (Or.inr (Or.inr (Or.inr (by simp))))⟩
    · exact Or.inr ⟨q ++ r ++ postR, Or.inr (Or.inl (by simp [String.append_assoc]))⟩

theorem plain_render (p : AsPath) : Plain p.render := by
  have hlit : ∀ s ∈ ["", " ", ",", "{", "}", "(", ")", "[", "]"], Plain s := by
    intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro c hc; simp at hc; try (subst hc; decide))
  have hbody : ∀ x : AsSet, Plain (",".intercalate (x.asns.toList.map toString)) := fun x =>
    plain_intercalate (hlit "," (by simp)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact plain_repr n)
  apply plain_intercalate (hlit " " (by simp))
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨seg, _, rfl⟩ := hx
  simp only [AsSet.toString_eq, AsSet.toString]
  split
  · exact hbody seg
  all_goals
    exact plain_append (plain_append (hlit _ (by simp)) (hbody seg)) (hlit _ (by simp))

end AsPath

end LeanBatfish
