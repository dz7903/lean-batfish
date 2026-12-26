import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_13_0 : (mkDest 13 0).ok = true := by native_decide
theorem ok_13_1 : (mkDest 13 1).ok = true := by native_decide
theorem ok_13_2 : (mkDest 13 2).ok = true := by native_decide
theorem ok_13_3 : (mkDest 13 3).ok = true := by native_decide
theorem ok_13_4 : (mkDest 13 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
