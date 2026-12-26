import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_9_0 : (mkDest 9 0).ok = true := by native_decide
theorem ok_9_1 : (mkDest 9 1).ok = true := by native_decide
theorem ok_9_2 : (mkDest 9 2).ok = true := by native_decide
theorem ok_9_3 : (mkDest 9 3).ok = true := by native_decide
theorem ok_9_4 : (mkDest 9 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
