import experiments.fattree.runs.trial.Defs

/-! Shortest paths win the selection, by the solver. -/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem dom (d : Nat) : Dominates (Cd d) (fun r => len r = d) := by
  dominates_vc [Cd, len]

end FatTree.Plain.K12.Trial
