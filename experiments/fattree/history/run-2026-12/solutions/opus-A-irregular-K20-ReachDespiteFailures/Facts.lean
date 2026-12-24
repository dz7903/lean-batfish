import experiments.fattree.runs.trial.Data

/-!
# The checks, by evaluation
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree.Sol

theorem allB_true : allB = true := by native_decide

theorem e00_lt : e00 < network.size := by native_decide

end FatTree.Irregular.K20.Sol
