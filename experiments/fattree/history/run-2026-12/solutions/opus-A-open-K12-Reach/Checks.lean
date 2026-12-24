import experiments.fattree.runs.trial.Data

/-! # The computed checks, by evaluation -/

namespace FatTree.Open.K12.Trial

theorem allChecks_true : allChecks FatTree.Open.K12.network = true := by native_decide

end FatTree.Open.K12.Trial
