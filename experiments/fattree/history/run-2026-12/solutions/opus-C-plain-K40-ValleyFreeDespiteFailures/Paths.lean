import experiments.fattree.runs.trial.Iface

/-!
# Shortest paths, from their rendering

The interfaces describe a shortest path by a regex on its rendering (`reC`, `reEP`). Here the
path itself is read back: a path whose rendering the regex finds is a list of single ASes, each
written as the regex's class at its position. The string reasoning is the solver's, one call
per way the path's segments can render (a number, or a set or confederation segment, which
starts with a bracket).
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The ASes of the aggregation routers. -/
def cAg : Regex := re% "^42000[0-3][0-9]1[01][0-9]$"
/-- The ASes of the aggregation routers of pod 0. -/
def cAg0 : Regex := re% "^42000001[01][0-9]$"
/-- The ASes of the cores. -/
def cCo : Regex := re% "^4200100[0-3][0-9][0-9]$"

/-- A string that starts with a bracket. -/
def StartsBr (t : String) : Prop := ∃ c b, t = c ++ b ∧ (c = "{" ∨ c = "(" ∨ c = "[")

/-- A segment renders as its AS, or starts with a bracket. -/
theorem seg_cases (s : AsSet) : (∃ a, s = AsSet.single a) ∨ StartsBr (toString s) := by
  obtain ⟨asns, conf⟩ := s
  by_cases h : asns.size = 1
  · cases conf
    · left
      obtain ⟨l⟩ := asns
      match l, h with
      | [a], _ => exact ⟨a, rfl⟩
    · right
      exact ⟨"(", ",".intercalate (asns.toList.map toString) ++ ")", by simp [AsSet.toString, h, String.append_assoc], Or.inr (Or.inl rfl)⟩
  · right
    cases conf
    · exact ⟨"{", ",".intercalate (asns.toList.map toString) ++ "}", by simp [AsSet.toString, h, String.append_assoc], Or.inl rfl⟩
    · exact ⟨"[", ",".intercalate (asns.toList.map toString) ++ "]", by simp [AsSet.toString, h, String.append_assoc], Or.inr (Or.inr rfl)⟩

theorem render_mk (l : List AsSet) : AsPath.render ⟨l⟩ = " ".intercalate (l.map toString) := rfl

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A space. -/
def reSpace : Regex := re% " "

/-- One or more digits, over character codes. -/
def digitsCre : Cre := .concat (.range 48 57) (.star (.range 48 57))

theorem digit_lang {c : Char} (h : c.isDigit = true) : (Cre.range 48 57).lang [c] := by
  refine ⟨c, rfl, ?_⟩
  simp [Char.isDigit] at h
  obtain ⟨h1, h2⟩ := h
  rw [← Char.toNat_val]
  rw [UInt32.le_iff_toNat_le] at h1 h2
  exact ⟨h1, h2⟩

theorem digits_star : ∀ (cs : List Char), (∀ c ∈ cs, c.isDigit = true) →
    Star (Cre.range 48 57).lang cs
  | [], _ => Star.nil
  | c :: cs, h => by
    have := Star.cons (u := [c]) (digit_lang (h c (List.mem_cons_self ..)))
      (digits_star cs fun d hd => h d (List.mem_cons_of_mem _ hd))
    simpa using this

theorem digitsCre_lang (n : Nat) : digitsCre.lang (toString n).toList := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    simp only [toString, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  obtain ⟨c, cs, hcs⟩ : ∃ c cs, (toString n).toList = c :: cs := by
    cases h : (toString n).toList with
    | nil =>
      simp only [toString, Nat.toList_repr] at h
      exact absurd h Nat.toDigits_ne_nil
    | cons c cs => exact ⟨c, cs, rfl⟩
  rw [hcs] at hd ⊢
  exact ⟨[c], cs, rfl, digit_lang (hd c (List.mem_cons_self ..)),
    digits_star cs fun d h => hd d (List.mem_cons_of_mem _ h)⟩

/-- A number is written without spaces. -/
theorem num_nospace (n : Nat) : Regex.find reSpace (toString n) = false := by
  have hincl : Cre.incl digitsCre (Cre.mkComp (findCre reSpace)) = true := by native_decide
  have hrep : reSpace.dropEmpty.repFree = true := by native_decide
  have hsafe : reSpace.dropEmpty.anchorsSafe = true := by native_decide
  have h := Cre.incl_sound hincl _ (digitsCre_lang n)
  rw [Cre.lang_mkComp_iff] at h
  have hf := find_iff_findCre reSpace (toString n) (plain_repr n) hrep hsafe
  cases hb : Regex.find reSpace (toString n)
  · rfl
  · exact absurd (hf.mp hb) h

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- A segment is a single AS, written as a number without spaces, or renders as a plain string
that starts with a bracket. -/
theorem seg_facts (s : AsSet) :
    (∃ a, s = AsSet.single a ∧ Plain (toString a) ∧ Regex.find reSpace (toString a) = false) ∨
      (Plain (toString s) ∧ StartsBr (toString s)) := by
  rcases seg_cases s with ⟨a, rfl⟩ | h
  · exact Or.inl ⟨a, rfl, plain_repr a, num_nospace a⟩
  · refine Or.inr ⟨?_, h⟩
    have := AsPath.plain_render #[s]
    simpa [AsPath.render] using this

theorem render_cons (s : AsSet) (l : List AsSet) (hl : l ≠ []) :
    AsPath.render ⟨s :: l⟩ = toString s ++ " " ++ AsPath.render ⟨l⟩ := by
  obtain ⟨t, l, rfl⟩ : ∃ t l', l = t :: l' := by
    cases l with
    | nil => exact absurd rfl hl
    | cons t l' => exact ⟨t, l', rfl⟩
  simp [AsPath.render, String.intercalate_cons_cons]

theorem render_one (s : AsSet) : AsPath.render ⟨[s]⟩ = toString s := by
  simp [AsPath.render]

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

set_option hygiene false in
/-- Name the strings of the segments `s1`, ..., `s5` (or of their ASes `a1`, ...), unfold
the bracket cases, and call the solver. -/
macro "segs_crush" : tactic => `(tactic| (
  all_goals simp only [AsSet.toString_eq, AsSet.toString_single] at *
  all_goals (try generalize toString a1 = t1 at *)
  all_goals (try generalize toString a2 = t2 at *)
  all_goals (try generalize toString a3 = t3 at *)
  all_goals (try generalize toString a4 = t4 at *)
  all_goals (try generalize AsSet.toString s1 = t1 at *)
  all_goals (try generalize AsSet.toString s2 = t2 at *)
  all_goals (try generalize AsSet.toString s3 = t3 at *)
  all_goals (try generalize AsSet.toString s4 = t4 at *)
  all_goals (try subst e1)
  all_goals (try subst e2)
  all_goals (try subst e3)
  all_goals (try subst e4)
  all_goals crush))

set_option maxHeartbeats 4000000 in
/-- A shortest path at the edge routers of pod 0: an aggregation router of pod 0, then
`edge0_0`. -/
theorem decode2 (p : AsPath) (h : Regex.find reC p.render = true) :
    ∃ a1 a2, p.toList = [.single a1, .single a2] ∧ Regex.find cAg0 (toString a1) = true ∧
      toString a2 = "4200000200" := by
  obtain ⟨l⟩ := p
  match l with
  | [] => exfalso; simp [AsPath.render] at h; crush
  | [s1] =>
    exfalso
    rw [render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩
    all_goals segs_crush
  | [s1, s2] =>
    rw [render_cons _ _ (by simp), render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩
    · refine ⟨a1, a2, rfl, ?_⟩
      segs_crush
    all_goals exfalso
    all_goals segs_crush
  | s1 :: s2 :: s3 :: rest =>
    exfalso
    rw [render_cons _ _ (by simp), render_cons _ _ (by simp)] at h
    have q3 := AsPath.plain_render ⟨s3 :: rest⟩
    generalize AsPath.render ⟨s3 :: rest⟩ = t3 at *
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩
    all_goals segs_crush

set_option maxHeartbeats 8000000 in
/-- A shortest path at the edge routers of the other pods: an aggregation router, a core, an
aggregation router of pod 0, then `edge0_0`. -/
theorem decode4 (p : AsPath) (h : Regex.find reEP p.render = true) :
    ∃ a1 a2 a3 a4, p.toList = [.single a1, .single a2, .single a3, .single a4] ∧
      Regex.find cAg (toString a1) = true ∧ Regex.find cCo (toString a2) = true ∧
      Regex.find cAg0 (toString a3) = true ∧ toString a4 = "4200000200" := by
  obtain ⟨l⟩ := p
  match l with
  | [] => exfalso; simp [AsPath.render] at h; crush
  | [s1] =>
    exfalso
    rw [render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩
    all_goals segs_crush
  | [s1, s2] =>
    exfalso
    rw [render_cons _ _ (by simp), render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩
    all_goals segs_crush
  | [s1, s2, s3] =>
    exfalso
    rw [render_cons _ _ (by simp), render_cons _ _ (by simp), render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩ <;>
    rcases seg_facts s3 with ⟨a3, rfl, q3, n3⟩ | ⟨q3, c3, b3, e3, hc3⟩
    all_goals segs_crush
  | [s1, s2, s3, s4] =>
    rw [render_cons _ _ (by simp), render_cons _ _ (by simp), render_cons _ _ (by simp),
      render_one] at h
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩ <;>
    rcases seg_facts s3 with ⟨a3, rfl, q3, n3⟩ | ⟨q3, c3, b3, e3, hc3⟩ <;>
    rcases seg_facts s4 with ⟨a4, rfl, q4, n4⟩ | ⟨q4, c4, b4, e4, hc4⟩
    · refine ⟨a1, a2, a3, a4, rfl, ?_⟩
      segs_crush
    all_goals exfalso
    all_goals segs_crush
  | s1 :: s2 :: s3 :: s4 :: s5 :: rest =>
    exfalso
    rw [render_cons _ _ (by simp), render_cons _ _ (by simp), render_cons _ _ (by simp),
      render_cons _ _ (by simp)] at h
    have q5 := AsPath.plain_render ⟨s5 :: rest⟩
    generalize AsPath.render ⟨s5 :: rest⟩ = t5 at *
    rcases seg_facts s1 with ⟨a1, rfl, q1, n1⟩ | ⟨q1, c1, b1, e1, hc1⟩ <;>
    rcases seg_facts s2 with ⟨a2, rfl, q2, n2⟩ | ⟨q2, c2, b2, e2, hc2⟩ <;>
    rcases seg_facts s3 with ⟨a3, rfl, q3, n3⟩ | ⟨q3, c3, b3, e3, hc3⟩ <;>
    rcases seg_facts s4 with ⟨a4, rfl, q4, n4⟩ | ⟨q4, c4, b4, e4, hc4⟩
    all_goals segs_crush

end FatTree.Plain.K40.Sol
