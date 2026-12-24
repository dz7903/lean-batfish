import experiments.fattree.runs.trial.Data

/-!
# The computed checks, evaluated

One evaluation computes the route table `Utable` and runs every check on it (about two
minutes).
-/

namespace FatTree.Open.K20.VF

theorem allChecks_true : allChecks Utable = true := by native_decide

end FatTree.Open.K20.VF
