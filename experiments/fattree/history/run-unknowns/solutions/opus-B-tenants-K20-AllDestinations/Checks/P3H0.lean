import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_3_0 : (mkDest 3 0).ok = true := by native_decide
theorem ok_3_1 : (mkDest 3 1).ok = true := by native_decide
theorem ok_3_2 : (mkDest 3 2).ok = true := by native_decide
theorem ok_3_3 : (mkDest 3 3).ok = true := by native_decide
theorem ok_3_4 : (mkDest 3 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
