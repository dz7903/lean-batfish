import LeanBatfishLib

/-!
# Reading an AS path back from its rendering

The interfaces state AS paths by their rendering (`AsPath.render`), the way the solver sees
them. The property, valley-freeness, is about the ASes of the path. A path whose rendering is
the rendering of a list of AS numbers, written in decimal and separated by spaces, is that
list of ASes (`asPath_of_render`): segment renderings have no space and are not empty, so the
rendering splits back into them, and a segment that renders as a number is that single AS.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish

/-- The rendering of a path of single ASes. -/
def renderNums (l : List Nat) : String := " ".intercalate (l.map Nat.repr)

theorem mem_intercalate {sep : List Char} : ∀ {xs : List (List Char)} {c : Char},
    c ∈ sep.intercalate xs → c ∈ sep ∨ ∃ x ∈ xs, c ∈ x
  | [], _, h => by simp at h
  | [x], _, h => Or.inr ⟨x, by simp, by simpa using h⟩
  | x :: y :: xs, c, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate h with h | ⟨z, hz, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩

theorem isDigit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (Nat.repr n).toList) :
    c.isDigit = true := by
  rw [Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem space_not_mem_repr (n : Nat) : ' ' ∉ (Nat.repr n).toList := fun h => by
  have := isDigit_of_mem_repr h
  revert this; decide

theorem repr_toList_ne_nil (n : Nat) : (Nat.repr n).toList ≠ [] := by
  rw [Nat.toList_repr]; exact Nat.toDigits_ne_nil

/-- A character of an AS set's rendering is a digit, a comma or a bracket. -/
theorem mem_asSet_toString {s : AsSet} {c : Char} (h : c ∈ s.toString.toList) :
    c.isDigit = true ∨ c = ',' ∨ c = '{' ∨ c = '}' ∨ c = '(' ∨ c = ')' ∨ c = '[' ∨ c = ']' := by
  have hbody : ∀ c, c ∈ (",".intercalate (s.asns.toList.map toString)).toList →
      c.isDigit = true ∨ c = ',' := by
    intro c hc
    rw [String.toList_intercalate] at hc
    rcases mem_intercalate hc with hc | ⟨x, hx, hc⟩
    · right; simpa using hc
    · left
      simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact isDigit_of_mem_repr hc
  unfold AsSet.toString at h
  split at h
  · rcases hbody c h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  all_goals
    simp only [String.toList_append, List.mem_append] at h
    rcases h with (h | h) | h
    · simp at h; subst h; simp
    · rcases hbody c h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · simp at h; subst h; simp

theorem space_not_mem_asSet (s : AsSet) : ' ' ∉ s.toString.toList := fun h => by
  rcases mem_asSet_toString h with h | h | h | h | h | h | h | h
  · revert h; decide
  all_goals cases h

theorem asSet_toString_ne_nil (s : AsSet) : s.toString.toList ≠ [] := by
  intro h
  exact AsSet.toString_ne_empty s (String.toList_inj.mp (by simpa using h))

/-- A segment that renders as a number is that single AS. -/
theorem asSet_of_toString {s : AsSet} {n : Nat} (h : s.toString = Nat.repr n) :
    s = AsSet.single n := by
  obtain ⟨⟨l⟩, conf⟩ := s
  -- A bracket would be a character of the rendering, which has only digits.
  have hnot : ∀ c, c ∈ (AsSet.toString ⟨⟨l⟩, conf⟩).toList → c.isDigit = true := by
    intro c hc; rw [h] at hc; exact isDigit_of_mem_repr hc
  match conf, l, hnot, h with
  | false, [a], _, h =>
    simp only [AsSet.toString, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have : a = n := Nat.repr_inj.mp h
    subst this; rfl
  | false, [], hnot, _ => exact absurd (hnot '{' (by simp [AsSet.toString])) (by decide)
  | false, _ :: _ :: _, hnot, _ => exact absurd (hnot '{' (by simp [AsSet.toString])) (by decide)
  | true, [_], hnot, _ => exact absurd (hnot '(' (by simp [AsSet.toString])) (by decide)
  | true, [], hnot, _ => exact absurd (hnot '[' (by simp [AsSet.toString])) (by decide)
  | true, _ :: _ :: _, hnot, _ => exact absurd (hnot '[' (by simp [AsSet.toString])) (by decide)

/-- Splitting at the first space. -/
theorem split_space : ∀ {x y a b : List Char}, ' ' ∉ x → ' ' ∉ y →
    (a = [] ∨ ∃ t, a = ' ' :: t) → (b = [] ∨ ∃ t, b = ' ' :: t) → x ++ a = y ++ b →
    x = y ∧ a = b
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], c :: y, _, _, _, hy, ha, _, h => by
    rcases ha with rfl | ⟨t, rfl⟩
    · simp at h
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hy
  | c :: x, [], _, _, hx, _, _, hb, h => by
    rcases hb with rfl | ⟨t, rfl⟩
    · simp at h
    · simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hx
  | c :: x, d :: y, a, b, hx, hy, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_space (fun h' => hx (List.mem_cons_of_mem _ h'))
      (fun h' => hy (List.mem_cons_of_mem _ h')) ha hb h
    exact ⟨by rw [this.1], this.2⟩

/-- Lists of words without spaces, none empty, joined with spaces, are equal when the joins
are. -/
theorem intercalate_inj : ∀ {xs ys : List (List Char)},
    (∀ x ∈ xs, x ≠ [] ∧ ' ' ∉ x) → (∀ y ∈ ys, y ≠ [] ∧ ' ' ∉ y) →
    [' '].intercalate xs = [' '].intercalate ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    exfalso
    cases ys with
    | nil => simp at h; exact (hy y (by simp)).1 h
    | cons z zs =>
      rw [List.intercalate_cons_cons] at h
      simp at h
  | x :: xs, [], hx, _, h => by
    exfalso
    cases xs with
    | nil => simp at h; exact (hx x (by simp)).1 h
    | cons z zs =>
      rw [List.intercalate_cons_cons] at h
      simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    have hrest : ∀ zs : List (List Char), [' '].intercalate (x :: zs) =
        x ++ (match zs with | [] => [] | _ :: _ => ' ' :: [' '].intercalate zs) := by
      intro zs; cases zs with
      | nil => simp
      | cons z zs => rw [List.intercalate_cons_cons]; simp
    have hrest' : ∀ zs : List (List Char), [' '].intercalate (y :: zs) =
        y ++ (match zs with | [] => [] | _ :: _ => ' ' :: [' '].intercalate zs) := by
      intro zs; cases zs with
      | nil => simp
      | cons z zs => rw [List.intercalate_cons_cons]; simp
    rw [hrest, hrest'] at h
    have hsp : ∀ zs : List (List Char), (match zs with
        | [] => ([] : List Char) | _ :: _ => ' ' :: [' '].intercalate zs) = [] ∨
        ∃ t, (match zs with | [] => ([] : List Char) | _ :: _ => ' ' :: [' '].intercalate zs) =
          ' ' :: t := by
      intro zs; cases zs with
      | nil => exact Or.inl rfl
      | cons z zs => exact Or.inr ⟨_, rfl⟩
    obtain ⟨rfl, h2⟩ := split_space (hx x (by simp)).2 (hy y (by simp)).2 (hsp xs) (hsp ys) h
    have hxs : ∀ x ∈ xs, x ≠ [] ∧ ' ' ∉ x := fun z hz => hx z (List.mem_cons_of_mem _ hz)
    have hys : ∀ y ∈ ys, y ≠ [] ∧ ' ' ∉ y := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons => simp at h2
    | cons z zs =>
      cases ys with
      | nil => simp at h2
      | cons w ws =>
        simp only [List.cons.injEq, true_and] at h2
        rw [intercalate_inj hxs hys h2]

/-- **A path that renders as a list of AS numbers is that list of single ASes.** -/
theorem asPath_of_render {p : AsPath} {l : List Nat} (h : p.render = renderNums l) :
    p.toList = l.map AsSet.single := by
  have h' := congrArg String.toList h
  simp only [AsPath.render, renderNums, String.toList_intercalate, List.map_map] at h'
  have heq := intercalate_inj
    (fun x hx => by
      simp only [List.mem_map, Function.comp] at hx
      obtain ⟨s, _, rfl⟩ := hx
      exact ⟨asSet_toString_ne_nil s, space_not_mem_asSet s⟩)
    (fun y hy => by
      simp only [List.mem_map, Function.comp] at hy
      obtain ⟨n, _, rfl⟩ := hy
      exact ⟨repr_toList_ne_nil n, space_not_mem_repr n⟩) h'
  clear h h'
  generalize p.toList = ps at heq ⊢
  induction ps generalizing l with
  | nil => cases l with
    | nil => rfl
    | cons => simp at heq
  | cons s ps ih => cases l with
    | nil => simp at heq
    | cons n l =>
      simp only [List.map_cons, Function.comp, List.cons.injEq] at heq ⊢
      exact ⟨asSet_of_toString (String.toList_inj.mp (by simpa using heq.1)), ih heq.2⟩

end FatTree.Irregular.K12.Trial
