import LeanBatfishLib

/-!
# Reading an AS path back from its rendering

A path that renders as a list of AS numbers separated by spaces is that list of plain AS
segments (`render_eq_list`). Used to read the tiers of a path from the rendering an interface
states.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish

theorem mem_intercalate' {α : Type} {sep : List α} {c : α} :
    ∀ {l : List (List α)}, c ∈ sep.intercalate l → c ∈ sep ∨ ∃ x ∈ l, c ∈ x
  | [], h => by simp at h
  | [x], h => by simp at h; exact Or.inr ⟨x, by simp, h⟩
  | x :: y :: l, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨x, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate' h with h | ⟨z, hz, hc⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hc⟩

theorem digit_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have h' : c ∈ n.repr.toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem body_no_space (l : List Nat) : ' ' ∉ (",".intercalate (l.map toString)).toList := by
  rw [String.toList_intercalate]
  intro h
  rcases mem_intercalate' h with h | ⟨x, hx, hc⟩
  · revert h; decide
  · simp only [List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨n, _, rfl⟩ := hx
    have := digit_of_mem_repr hc
    revert this; decide

theorem seg_no_space (s : AsSet) : ' ' ∉ s.toString.toList := by
  unfold AsSet.toString
  have hb := body_no_space s.asns.toList
  split <;> simp_all [String.toList_append]

theorem seg_ne_nil (s : AsSet) : s.toString.toList ≠ [] := by
  intro h
  exact AsSet.toString_ne_empty s (String.toList_eq_nil_iff.mp h)

theorem repr_ne_nil (n : Nat) : (toString n).toList ≠ [] := by
  intro h
  have : n.repr = "" := String.toList_eq_nil_iff.mp h
  exact Nat.repr_ne_empty this

theorem seg_eq_single {s : AsSet} {n : Nat} (h : s.toString = toString n) : s = AsSet.single n := by
  obtain ⟨asns, conf⟩ := s
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => digit_of_mem_repr hc
  have bad : ∀ c : Char, c.isDigit = false → ∀ t u : String, (c.toString ++ t ++ u) = toString n → False := by
    intro c hc t u he
    have hm : c ∈ (toString n).toList := by rw [← he]; simp [String.toList_append]
    rw [hd c hm] at hc; cases hc
  unfold AsSet.toString at h
  cases conf <;> by_cases hs : asns.size = 1 <;> simp only [hs] at h
  · obtain ⟨l⟩ := asns
    match l, hs with
    | [a], _ =>
      have h1 : ",".intercalate [toString a] = toString a := by simp
      simp only [List.map_cons, List.map_nil] at h
      rw [h1] at h
      have : a = n := Nat.repr_inj.mp h
      subst this; rfl
  · exact (bad '{' (by decide) _ _ h).elim
  · exact (bad '(' (by decide) _ _ h).elim
  · exact (bad '[' (by decide) _ _ h).elim

theorem map_segs : ∀ (ps : List AsSet) (ns : List Nat),
    ps.map (fun s => s.toString.toList) = ns.map (fun n => (toString n).toList) →
    ps = ns.map AsSet.single
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ps, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.map_cons, seg_eq_single (String.toList_inj.mp h.1), map_segs ps ns h.2]

theorem render_eq_list (p : AsPath) (ns : List Nat) (hns : ns ≠ [])
    (h : p.render = " ".intercalate (ns.map toString)) : p.toList = ns.map AsSet.single := by
  have h2 := congrArg String.toList h
  simp only [AsPath.render, String.toList_intercalate, List.map_map] at h2
  have hsp : (" " : String).toList = [' '] := by decide
  rw [hsp] at h2
  have hnum : ∀ l ∈ ns.map (String.toList ∘ toString), ' ' ∉ l := by
    intro l hl; simp only [List.mem_map, Function.comp] at hl
    obtain ⟨m, _, rfl⟩ := hl
    exact fun hc => by have := digit_of_mem_repr hc; revert this; decide
  by_cases hp : p.toList = []
  · exfalso
    rw [hp] at h2
    obtain ⟨n, ns', rfl⟩ := List.exists_cons_of_ne_nil hns
    have := (congrArg (List.splitOn ' ') h2).symm
    rw [List.splitOn_intercalate ' ' hnum (by simp)] at this
    simp at this
  · have := congrArg (List.splitOn ' ') h2
    rw [List.splitOn_intercalate ' ' hnum (by simpa using hns)] at this
    rw [List.splitOn_intercalate ' ' (by
      intro l hl; simp only [List.mem_map, Function.comp] at hl
      obtain ⟨s, _, rfl⟩ := hl
      exact seg_no_space s) (by simpa using hp)] at this
    exact map_segs _ _ this

end FatTree.Guarded.K4.Proof
