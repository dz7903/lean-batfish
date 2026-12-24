import experiments.fattree.runs.trial.Defs

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree

theorem chkIndex_ok : chkIndex = true := by native_decide
theorem chk12_ok : chk12 = true := by native_decide
theorem chkOther_ok : ((List.range 20).all fun j => j == 12 || chkOther j) = true := by native_decide
theorem stepCheck_ok : N.stepCheck = true := by native_decide

end FatTreeTrial
