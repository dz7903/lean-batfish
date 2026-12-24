import LeanBatfishLib

/-!
# An AS path of single ASes is determined by its rendering

`render_eq_nums`: if a path renders as the AS numbers of `l` separated by spaces, it is the path
of the single ASes of `l`. The interfaces state AS paths by their rendering; this lemma recovers
the path, whose ASes decide the tiers of `FatTree.ValleyFree`.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish

theorem sep_split {c : Char} : ∀ {x y A B : List Char}, c ∉ x → c ∉ y →
    x ++ c :: A = y ++ c :: B → x = y ∧ A = B
  | [], [], _, _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], b :: y, _, _, _, hy, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hy
  | a :: x, [], _, _, hx, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hx
  | a :: x, b :: y, _, _, hx, hy, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := sep_split (fun hm => hx (List.mem_cons_of_mem _ hm))
      (fun hm => hy (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem intercalate_inj {c : Char} : ∀ {xs ys : List (List Char)}, xs ≠ [] → ys ≠ [] →
    (∀ x ∈ xs, c ∉ x) → (∀ y ∈ ys, c ∉ y) → [c].intercalate xs = [c].intercalate ys → xs = ys
  | [x], [y], _, _, _, _, h => by simpa using h
  | [x], y :: y' :: ys, _, _, hx, _, h => by
    simp only [List.intercalate_singleton, List.intercalate_cons_cons] at h
    exact absurd (h ▸ (by simp)) (hx x (by simp))
  | x :: x' :: xs, [y], _, _, _, hy, h => by
    simp only [List.intercalate_singleton, List.intercalate_cons_cons] at h
    exact absurd (h ▸ (by simp)) (hy y (by simp))
  | x :: x' :: xs, y :: y' :: ys, _, _, hx, hy, h => by
    simp only [List.intercalate_cons_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h2⟩ := sep_split (hx x (by simp)) (hy y (by simp)) h
    rw [intercalate_inj (xs := x' :: xs) (ys := y' :: ys) (by simp) (by simp)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h2]
  | [], _, h, _, _, _, _ => absurd rfl h
  | _, [], _, h, _, _, _ => absurd rfl h

theorem digit_of_mem_repr {n : Nat} {ch : Char} (h : ch ∈ (toString n).toList) :
    ch.isDigit = true := by
  have e : toString n = n.repr := rfl
  rw [e, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem mem_intercalate_toList {sep : String} : ∀ {l : List String} {ch : Char},
    ch ∈ (sep.intercalate l).toList → ch ∈ sep.toList ∨ ∃ x ∈ l, ch ∈ x.toList
  | [], _, h => by simp at h
  | [x], _, h => Or.inr ⟨x, by simp, by simpa using h⟩
  | x :: y :: l, ch, h => by
    rw [String.intercalate_cons_cons] at h
    simp only [String.toList_append, List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate_toList h with h | ⟨z, hz, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, h⟩

theorem body_chars {s : AsSet} {ch : Char}
    (h : ch ∈ (",".intercalate (s.asns.toList.map toString)).toList) :
    ch = ',' ∨ ch.isDigit = true := by
  rcases mem_intercalate_toList h with h | ⟨x, hx, h⟩
  · left; simpa using h
  · right
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact digit_of_mem_repr h

theorem space_not_mem_seg (s : AsSet) : ' ' ∉ s.toString.toList := by
  intro h
  unfold AsSet.toString at h
  split at h
  all_goals
    simp only [String.toList_append, List.mem_append] at h
    first
    | (rcases body_chars h with h | h <;> revert h <;> decide)
    | (rcases h with (h | h) | h
       · revert h; decide
       · rcases body_chars h with h | h <;> revert h <;> decide
       · revert h; decide)

theorem seg_eq {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  unfold AsSet.toString at h
  split at h
  · rename_i hc hsz
    obtain ⟨asns, conf⟩ := s
    simp only at hc hsz h
    subst hc
    obtain ⟨l⟩ := asns
    match l, hsz with
    | [m], _ =>
      have : m = n := Nat.repr_injective (by simpa using h)
      subst this; rfl
  all_goals exfalso; have h2 := congrArg String.toList h; simp only [String.toList_append] at h2
  · have hd := digit_of_mem_repr (n := n) (ch := '{') (by rw [← h2]; simp); revert hd; decide
  · have hd := digit_of_mem_repr (n := n) (ch := '(') (by rw [← h2]; simp); revert hd; decide
  · have hd := digit_of_mem_repr (n := n) (ch := '[') (by rw [← h2]; simp); revert hd; decide

theorem segs_eq : ∀ {segs : List AsSet} {l : List Nat},
    segs.map (fun s => s.toString.toList) = l.map (fun n => (toString n).toList) →
    segs = l.map AsSet.single
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: segs, n :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.map_cons, seg_eq (String.ext h.1), segs_eq h.2]

theorem repr_toList_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  have e : toString n = n.repr := rfl
  rw [e]
  intro h
  have := congrArg List.length h
  simp at this

/-- **A path of single ASes is determined by its rendering.** -/
theorem render_eq_nums {p : AsPath} {l : List Nat} (hl : l ≠ [])
    (h : p.render = " ".intercalate (l.map toString)) : p = (l.map AsSet.single).toArray := by
  have h2 := congrArg String.toList h
  simp only [AsPath.render, String.toList_intercalate, List.map_map] at h2
  have hsp : " ".toList = [' '] := rfl
  rw [hsp] at h2
  have hp : p.toList ≠ [] := by
    intro he
    rw [he] at h2
    obtain ⟨n, l', rfl⟩ : ∃ n l', l = n :: l' := by
      cases l with
      | nil => exact absurd rfl hl
      | cons n l' => exact ⟨n, l', rfl⟩
    cases l' with
    | nil => simp at h2
    | cons m l'' =>
      simp only [List.map_nil, List.intercalate_nil, List.map_cons, List.intercalate_cons_cons] at h2
      exact repr_toList_ne_nil n (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h2.symm).1).1
  have heq := intercalate_inj (c := ' ') (by simpa using hp) (by simpa using hl)
    (by
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact space_not_mem_seg s)
    (by
      intro y hy
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hy
      intro hm
      have := digit_of_mem_repr hm
      revert this; decide) h2
  have := segs_eq (segs := p.toList) (l := l) (by simpa [Function.comp_def] using heq)
  rw [← this]

end FatTree.Guarded.K12.Trial
