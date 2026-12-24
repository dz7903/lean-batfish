import experiments.fattree.runs.trial.LinkLemmas

/-!
# Selection: among the routes of an interface, the shortest ones win (by the solver)
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem dom1 : Dominates (P 1) (S 1) := by dominates_vc [P, S, Learned, Short]
theorem dom2 : Dominates (P 2) (S 2) := by dominates_vc [P, S, Learned, Short]
theorem dom3 : Dominates (P 3) (S 3) := by dominates_vc [P, S, Learned, Short]
theorem dom4 : Dominates (P 4) (S 4) := by dominates_vc [P, S, Learned, Short]

end FatTree.Plain.K4.Trial
