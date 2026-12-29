import experiments.fattree.runs.trial.Session

/-! # Deciding what a route map does from the values of its guards -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Policy

def rmOutcome (gv : Guard → Option Bool) : RM → Option (Option (List SetSt))
  | .permit sets => some (some sets)
  | .deny g rest => match gv g with
    | some true => some none
    | some false => rmOutcome gv rest
    | none => none
  | .permitIf g sets => match gv g with
    | some true => some (some sets)
    | some false => some none
    | none => none

theorem run_of_outcome {c : Configuration} {r : Route} {gv : Guard → Option Bool}
    (hg : ∀ g b, gv g = some b → g.Val c r b) :
    ∀ {rm : RM} {o : Option (List SetSt)}, rmOutcome gv rm = some o → rm.Run c r o := by
  intro rm
  induction rm with
  | permit sets => intro o h; simp only [rmOutcome, Option.some.injEq] at h; exact h.symm
  | deny g rest ih =>
    intro o h
    simp only [rmOutcome] at h
    split at h
    · rename_i hv; simp only [Option.some.injEq] at h; exact Or.inl ⟨hg g true hv, h.symm⟩
    · rename_i hv; exact Or.inr ⟨hg g false hv, ih h⟩
    · cases h
  | permitIf g sets =>
    intro o h
    simp only [rmOutcome] at h
    split at h
    · rename_i hv; simp only [Option.some.injEq] at h; exact Or.inl ⟨hg g true hv, h.symm⟩
    · rename_i hv; simp only [Option.some.injEq] at h; exact Or.inr ⟨hg g false hv, h.symm⟩
    · cases h

end FatTree.Paths.K4.Trial
