import experiments.fattree.runs.trial.Guards

/-!
# Abstract evaluation of route maps

Each guard gets the list of values it may take (`pg`); `rmAll` lists the outcomes a chain may
have. `rmAll_sound`: the actual outcome is among them, and exists when no reachable guard is
unknown (`rmDef`).
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

def rmAll (pg : BooleanExpr → List Bool) : Nat → Statement → List (Bool × List Statement)
  | 0, _ => []
  | n+1, s => match s with
    | .static .returnLocalDefaultAction => [(false, [])]
    | .traceable body => (bodySem body.toList).toList
    | .ifThen g ts fs => match ts.toList, fs.toList with
       | [t], [e] => (if true ∈ pg g then rmAll pg n t else []) ++
                     (if false ∈ pg g then rmAll pg n e else [])
       | _, _ => []
    | _ => []

/-- Every path through the chain reaches an outcome. -/
def rmDef (pg : BooleanExpr → List Bool) : Nat → Statement → Bool
  | 0, _ => false
  | n+1, s => match s with
    | .static .returnLocalDefaultAction => true
    | .traceable body => (bodySem body.toList).isSome
    | .ifThen g ts fs => match ts.toList, fs.toList with
       | [t], [e] => !(pg g).isEmpty && (!(true ∈ pg g) || rmDef pg n t) &&
                     (!(false ∈ pg g) || rmDef pg n e)
       | _, _ => false
    | _ => false

/-- The actual guard values `gv` are among `pg`, and defined where `pg` is not empty. -/
structure PGOk (gv : BooleanExpr → Option Bool) (pg : BooleanExpr → List Bool) : Prop where
  mem : ∀ g b, gv g = some b → pg g ≠ [] → b ∈ pg g
  def_ : ∀ g, pg g ≠ [] → ∃ b, gv g = some b

theorem rmAll_sound (gv : BooleanExpr → Option Bool) (pg : BooleanExpr → List Bool) (h : PGOk gv pg) :
    ∀ n s r, rmDef pg n s = true → rmSem gv n s = some r → r ∈ rmAll pg n s := by
  intro n
  induction n with
  | zero => intro s r _ hr; simp [rmSem] at hr
  | succ n ih =>
    intro s r hd hr
    simp only [rmSem] at hr
    simp only [rmAll]
    split at hr
    · simp at hr; subst hr; simp
    · simp [hr]
    · split at hr
      · rename_i t e hts hfs
        simp only [hts, hfs]
        simp only [rmDef, hts, hfs, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
          Bool.or_eq_true, decide_eq_false_iff_not] at hd
        obtain ⟨⟨hne, ht⟩, he⟩ := hd
        split at hr
        · rename_i hg
          have := h.mem _ _ hg hne
          simp only [List.mem_append]
          left; simp only [this, ite_true, decide_true]
          exact ih t r (ht.resolve_left (by simpa using this)) hr
        · rename_i hg
          have := h.mem _ _ hg hne
          simp only [List.mem_append]
          right; simp only [this, ite_true, decide_true]
          exact ih e r (he.resolve_left (by simpa using this)) hr
        · cases hr
      · cases hr
    · cases hr

theorem rmDef_some (gv : BooleanExpr → Option Bool) (pg : BooleanExpr → List Bool) (h : PGOk gv pg) :
    ∀ n s, rmDef pg n s = true → ∃ r, rmSem gv n s = some r := by
  intro n
  induction n with
  | zero => intro s hs; simp [rmDef] at hs
  | succ n ih =>
    intro s hs
    simp only [rmDef] at hs
    simp only [rmSem]
    split at hs
    · exact ⟨_, rfl⟩
    · simp only [Option.isSome_iff_exists] at hs
      exact hs
    · rename_i g ts fs
      split at hs
      · rename_i t e hts hfs
        simp only [hts, hfs]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true,
          decide_eq_false_iff_not] at hs
        obtain ⟨⟨hne, ht⟩, he⟩ := hs
        obtain ⟨b, hb⟩ := h.def_ g hne
        have hmem := h.mem g b hb hne
        rw [hb]
        cases b with
        | true =>
          rcases ht with ht | ht
          · exact absurd hmem ht
          · exact ih t ht
        | false =>
          rcases he with he | he
          · exact absurd hmem he
          · exact ih e he
      · simp at hs
    · simp at hs

end FT
