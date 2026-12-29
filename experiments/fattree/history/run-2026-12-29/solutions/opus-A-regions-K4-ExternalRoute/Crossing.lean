import experiments.fattree.runs.trial.K4Facts

/-!
# The crossing facts (OPEN)

The facts about single routes crossing single sessions. Not proved: see `NOTES.md`.
-/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

theorem crossing (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    Crossing p t := by
  sorry

end Trial.K4
