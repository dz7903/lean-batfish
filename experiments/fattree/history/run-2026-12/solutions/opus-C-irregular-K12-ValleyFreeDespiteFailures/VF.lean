import experiments.fattree.runs.trial.Paths

/-!
# Valley-free paths from the interfaces

A route in an interface has an AS path whose rendering one of the role's regexes finds. The
regex is included in a union of patterns (`Paths.lean`), so the rendering is the AS numbers of
one choice in a pattern, separated by spaces. A rendering made only of AS numbers and spaces is
that of the path of those AS numbers (`render_eq_join`), whose tiers are the pattern's: the
path is valley-free when the pattern's tiers are, which is checked by computation.
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-! ## Patterns -/

/-- Two lists related elementwise. -/
inductive Rel2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Rel2 R [] []
  | cons {a b as bs} : R a b → Rel2 R as bs → Rel2 R (a :: as) (b :: bs)

theorem lang_wordOf {s : String} {w : List Char} (h : (wordOf s).lang w) : w = s.toList :=
  Cre.map_toNat_inj.mp h

theorem lang_tokCre {S : List Nat} {w : List Char} (h : (tokCre S).lang w) :
    ∃ a ∈ S, w = (toString a).toList := by
  rw [tokCre, Cre.lang_unionOf] at h
  obtain ⟨c, hc, hw⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact ⟨a, ha, lang_wordOf hw⟩

/-- AS numbers in decimal, separated by spaces. -/
def joinSp (l : List Nat) : List Char := [' '].intercalate (l.map fun a => (toString a).toList)

theorem lang_patCre : ∀ (pat : List (List Nat)) (w : List Char), (patCre pat).lang w →
    ∃ as : List Nat, Rel2 (· ∈ ·) as pat ∧ w = joinSp as
  | [], w, h => by simp [patCre, Cre.lang, reNone] at h
  | [S], w, h => by
    obtain ⟨a, ha, rfl⟩ := lang_tokCre h
    exact ⟨[a], .cons ha .nil, by simp [joinSp]⟩
  | S :: S' :: rest, w, h => by
    obtain ⟨u, v, rfl, hu, u2, v2, rfl, hsp, hrest⟩ := h
    obtain ⟨a, ha, rfl⟩ := lang_tokCre hu
    have hsp' : u2 = [' '] := lang_wordOf hsp
    subst hsp'
    obtain ⟨as, has, rfl⟩ := lang_patCre (S' :: rest) v2 hrest
    refine ⟨a :: as, .cons ha has, ?_⟩
    cases as with
    | nil => cases has
    | cons b bs => simp [joinSp, List.intercalate_cons_cons]

/-! ## Renderings -/

theorem mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have e : toString n = Nat.repr n := rfl
  rw [e, Nat.toList_repr] at h
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem mem_icl {sep : List Char} : ∀ {ls : List (List Char)} {c : Char},
    c ∈ sep.intercalate ls → c ∈ sep ∨ ∃ l ∈ ls, c ∈ l
  | [], c, h => by simp at h
  | [l], c, h => Or.inr ⟨l, by simp, by simpa using h⟩
  | l :: l' :: ls, c, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨l, by simp, h⟩
    · exact Or.inl h
    · rcases mem_icl h with h | ⟨m, hm, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hc⟩

theorem body_no_space (s : AsSet) :
    ' ' ∉ (",".intercalate (s.asns.toList.map toString)).toList := by
  rw [String.toList_intercalate]
  intro hm
  rcases mem_icl hm with h1 | ⟨l, hl, hc⟩
  · simp at h1
  · simp only [List.map_map, List.mem_map] at hl
    obtain ⟨n, _, rfl⟩ := hl
    have := mem_repr hc
    revert this; decide

theorem seg_no_space (s : AsSet) : ' ' ∉ s.toString.toList := by
  have hb := body_no_space s
  simp only [String.toList_intercalate, List.map_map] at hb
  have hc : ",".toList = [','] := rfl
  rw [hc] at hb
  unfold AsSet.toString
  split <;> simp [String.toList_append, hb]

theorem digit_head {a : Nat} {c : Char} {l : List Char} (h : c :: l = (toString a).toList)
    (hc : c.isDigit = false) : False := by
  have : c ∈ (toString a).toList := by rw [← h]; simp
  rw [mem_repr this] at hc; cases hc

theorem seg_eq {s : AsSet} {a : Nat} (h : s.toString = toString a) : s = AsSet.single a := by
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h
  split at h
  · rename_i hc hsz
    obtain ⟨b, rfl⟩ := Array.size_eq_one_iff.mp hsz
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have hb : b = a := Nat.repr_injective h
    subst hb hc
    rfl
  all_goals
    exfalso
    have h' := congrArg String.toList h
    simp only [String.toList_append] at h'
    exact digit_head h' (by decide)

theorem split_sep : ∀ {x y x' y' : List Char}, ' ' ∉ x → ' ' ∉ x' →
    x ++ ' ' :: y = x' ++ ' ' :: y' → x = x' ∧ y = y'
  | [], y, [], y', _, _, h => by simpa using h
  | [], y, c :: x', y', _, hx', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) hx'
  | c :: x, y, [], y', hx, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self ..) hx
  | c :: x, y, c' :: x', y', hx, hx', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_sep (fun hm => hx (List.mem_cons_of_mem _ hm))
      (fun hm => hx' (List.mem_cons_of_mem _ hm)) h
    exact ⟨by rw [this.1], this.2⟩

theorem icl_inj : ∀ {xs ys : List (List Char)}, xs ≠ [] → ys ≠ [] →
    (∀ x ∈ xs, ' ' ∉ x) → (∀ y ∈ ys, ' ' ∉ y) →
    [' '].intercalate xs = [' '].intercalate ys → xs = ys
  | [], _, h, _, _, _, _ => absurd rfl h
  | _, [], _, h, _, _, _ => absurd rfl h
  | [x], [y], _, _, _, _, h => by simpa using h
  | [x], y :: y' :: ys, _, _, hx, _, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.intercalate_singleton] at h
    exact absurd (h ▸ by simp) (hx x (by simp))
  | x :: x' :: xs, [y], _, _, _, hy, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.intercalate_singleton] at h
    exact absurd (h ▸ by simp) (hy y (by simp))
  | x :: x' :: xs, y :: y' :: ys, _, _, hx, hy, h => by
    rw [List.intercalate_cons_cons, List.intercalate_cons_cons] at h
    simp only [List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h2⟩ := split_sep (hx x (by simp)) (hy y (by simp)) h
    have := icl_inj (xs := x' :: xs) (ys := y' :: ys) (by simp) (by simp)
      (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h2
    rw [this]

theorem map_eq_map {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, xs.map f = ys.map g → Rel2 (fun x y => f x = g y) xs ys
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (map_eq_map h.2)

theorem forall2_eq {xs : List AsSet} {as : List Nat}
    (h : Rel2 (fun (x : AsSet) (a : Nat) => x.toString.toList = (toString a).toList) xs as) :
    xs = as.map AsSet.single := by
  induction h with
  | nil => rfl
  | cons hxa _ ih => rw [List.map_cons, ih, seg_eq (String.toList_inj.mp hxa)]

/-- **A rendering made of AS numbers is the path of those AS numbers.** -/
theorem render_eq_join {p : AsPath} {as : List Nat} (has : as ≠ [])
    (h : p.render.toList = joinSp as) : p.toList = as.map AsSet.single := by
  simp only [AsPath.render, String.toList_intercalate, List.map_map, joinSp] at h
  have hp : p.toList ≠ [] := by
    intro he
    rw [he] at h
    obtain ⟨a, as', rfl⟩ := List.exists_cons_of_ne_nil has
    cases as' with
    | nil =>
      simp at h
    | cons b bs =>
      simp [List.intercalate_cons_cons] at h
  refine forall2_eq (map_eq_map (icl_inj (by simpa using hp) (by simpa using has) ?_ ?_ h))
  · intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact seg_no_space s
  · intro y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    intro hm
    have := mem_repr hm
    revert this; decide

end FatTree.Irregular.K12.VF
