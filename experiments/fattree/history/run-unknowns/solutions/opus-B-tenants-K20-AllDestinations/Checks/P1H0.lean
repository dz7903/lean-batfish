import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_1_0 : (mkDest 1 0).ok = true := by native_decide
theorem ok_1_1 : (mkDest 1 1).ok = true := by native_decide
theorem ok_1_2 : (mkDest 1 2).ok = true := by native_decide
theorem ok_1_3 : (mkDest 1 3).ok = true := by native_decide
theorem ok_1_4 : (mkDest 1 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
