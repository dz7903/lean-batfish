import LeanBatfishLib.Smt.SmtRe

/-!
# Replaying cvc5's reasoning about regular membership

Lean proofs of the inference and rewrite rules cvc5's certificates (CPC) use about `str.in_re`
and regular languages, registered with `crush`. Languages are the predicates of
`LeanBatfish.Smt.RegLan`, so a rewrite between two regexes is an equality of languages, proved by
extensionality.
-/

namespace LeanBatfish.Smt

theorem reUnion_assoc (a b c : RegLan) : reUnion (reUnion a b) c = reUnion a (reUnion b c) := by
  funext w; simp [reUnion, or_assoc]

theorem reUnion_comm (a b : RegLan) : reUnion a b = reUnion b a := by
  funext w; simp [reUnion, or_comm]

theorem reUnion_left_comm (a b c : RegLan) : reUnion a (reUnion b c) = reUnion b (reUnion a c) := by
  funext w; simp only [reUnion, eq_iff_iff]; constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]

theorem reUnion_self (a : RegLan) : reUnion a a = a := by
  funext w; simp [reUnion]

theorem reConcat_assoc (a b c : RegLan) :
    reConcat (reConcat a b) c = reConcat a (reConcat b c) := by
  funext w
  simp only [reConcat, eq_iff_iff]
  constructor
  · rintro ⟨_, v, rfl, ⟨x, y, rfl, hx, hy⟩, hv⟩
    exact ⟨x, y ++ v, by simp, hx, y, v, rfl, hy, hv⟩
  · rintro ⟨u, _, rfl, hu, ⟨x, y, rfl, hx, hy⟩⟩
    exact ⟨u ++ x, y, by simp, ⟨u, x, rfl, hu, hx⟩, hy⟩

theorem reConcat_empty_left (a : RegLan) : reConcat (reStr "") a = a := by
  funext w; simp only [reConcat, reStr, eq_iff_iff]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩; simp at hu; subst hu; simpa using hv
  · intro h; exact ⟨[], w, by simp, by simp, h⟩

theorem reConcat_empty_right (a : RegLan) : reConcat a (reStr "") = a := by
  funext w; simp only [reConcat, reStr, eq_iff_iff]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩; simp at hv; subst hv; simpa using hu
  · intro h; exact ⟨w, [], by simp, h, by simp⟩

/-- `re.range "c" "c"` is `str.to_re "c"` (cvc5 leaves this step to a `trust`). -/
theorem reRange_single (c : Char) :
    reRange (String.singleton c) (String.singleton c) = reStr (String.singleton c) := by
  funext w
  simp only [reRange, reStr, String.toList_singleton, List.cons.injEq, and_true, eq_iff_iff]
  constructor
  · rintro ⟨a, b, d, rfl, rfl, rfl, h1, h2⟩; simp [Char.le_antisymm h2 h1]
  · rintro rfl; exact ⟨c, c, c, rfl, rfl, rfl, Char.le_refl c, Char.le_refl c⟩

theorem reStr_append (a b : String) : reConcat (reStr a) (reStr b) = reStr (a ++ b) := by
  funext w; simp only [reConcat, reStr, String.toList_append, eq_iff_iff]
  constructor
  · rintro ⟨u, v, rfl, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, _, rfl, rfl, rfl⟩

theorem reStr_append_left (a b : String) (r : RegLan) :
    reConcat (reStr a) (reConcat (reStr b) r) = reConcat (reStr (a ++ b)) r := by
  rw [← reConcat_assoc, reStr_append]

/-- `re.range s s` is `str.to_re s` for a one-character string. -/
theorem reRange_self {s : String} (h : s.length = 1) : reRange s s = reStr s := by
  obtain ⟨c, hc⟩ : ∃ c, s.toList = [c] := List.length_eq_one_iff.mp (by rw [String.length_toList]; exact h)
  funext w
  simp only [reRange, reStr, hc, List.cons.injEq, and_true, eq_iff_iff]
  constructor
  · rintro ⟨a, b, d, rfl, rfl, rfl, h1, h2⟩; simp [Char.le_antisymm h2 h1]
  · rintro rfl; exact ⟨c, c, c, rfl, rfl, rfl, Char.le_refl c, Char.le_refl c⟩

theorem inRe_none (s : String) : InRe s reNone = False := rfl
theorem inRe_str (s t : String) : InRe s (reStr t) = (s = t) := by
  simp [InRe, reStr, String.toList_inj]
theorem inRe_comp (s : String) (a : RegLan) : InRe s (reComp a) = ¬ InRe s a := rfl
theorem inRe_all (s : String) : InRe s reAll = True := rfl

theorem star_allChar (w : List Char) : Star reAllChar w := by
  induction w with
  | nil => exact Star.nil
  | cons c w ih => exact Star.cons (u := [c]) (by simp [reAllChar]) ih

theorem reAll_eq : reAll = reStar reAllChar := by
  funext w; exact propext ⟨fun _ => star_allChar w, fun _ => trivial⟩

theorem inRe_sigma_star (s : String) : InRe s (reStar reAllChar) = True := by
  simp only [InRe, eq_iff_iff, iff_true]; exact star_allChar _

/-! ## Strings -/

theorem string_length_pos (t : String) :
    (Int.ofNat t.length = 0 ∧ t = "") ∨ Int.ofNat t.length > 0 := by
  by_cases h : t.length = 0
  · left; refine ⟨by simp [h], ?_⟩
    exact String.length_eq_zero_iff.mp h
  · right; have : 0 < t.length := Nat.pos_of_ne_zero h
    simp only [Int.ofNat_eq_natCast, gt_iff_lt]; omega

open Lean Elab Tactic Meta in
/-- Fails unless the goal is an equation of languages. -/
elab "guard_lang_eq" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let some (ty, _, _) := t.consumeMData.eq? | throwError "not an equation"
  unless ← isDefEq ty (mkConst ``RegLan) do throwError "not an equation of languages"

open Lean Elab Tactic Meta in
/-- Runs `tac` and states its proof with the goal as it was. `simp`'s definitional steps (such
as merging string literals) leave the type of its proof differing from the goal by unfolding;
replay compares the two without unfolding concatenation (see `ReplayStrings`). -/
elab "hinted " tac:tactic : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← goal.getType
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let rest ← Tactic.run m.mvarId! (evalTactic tac)
  unless rest.isEmpty do throwError "hinted: goals remain"
  goal.assign (← mkExpectedTypeHint (← instantiateMVars m) ty)
  replaceMainGoal []

/-- Normalizes unions and concatenations of languages: associativity, units, literal strings
merged, and, last, commutativity of unions. -/
macro "lang_aci" : tactic => `(tactic| hinted (
  guard_lang_eq <;>
  first
  | rfl
  | (simp only [reUnion_assoc, reUnion_self, reConcat_assoc, reConcat_empty_left,
      reConcat_empty_right, reStr_append_left, reStr_append, String.reduceAppend]; done)
  | (simp only [reUnion_assoc, reUnion_self, reConcat_assoc, reConcat_empty_left,
      reConcat_empty_right, reStr_append_left, reStr_append, String.reduceAppend, reUnion_comm,
      reUnion_left_comm]; done)))

register_replay_rule CPC high << ("aci_norm" ..) => by lang_aci >>
register_replay_rule CPC high << ("trust" ..) => by
  first
  | exact reRange_self (by decide +kernel)
  | exact (reRange_self (by decide +kernel)).symm
  | lang_aci >>
register_replay_rule CPC high << ("string_length_pos" ..) => by
  first
  | exact string_length_pos _
  | (rcases string_length_pos _ with h | h <;> simp_all <;> omega) >>
register_replay_rule CPC high << ("re-concat-merge" ..) => by lang_aci >>
register_replay_rule CPC high << ("re-all-elim" ..) => by exact reAll_eq >>
register_replay_rule CPC high << ("re-in-empty" ..) => by simp [inRe_none] >>
register_replay_rule CPC high << ("re-in-cstring" ..) => by simp [inRe_str] >>
register_replay_rule CPC high << ("re-in-comp" ..) => by simp [inRe_comp] >>
register_replay_rule CPC high << ("re-in-sigma-star" ..) => by simp [inRe_sigma_star] >>

end LeanBatfish.Smt
