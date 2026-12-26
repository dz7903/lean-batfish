import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_5_0 : (mkDest 5 0).ok = true := by native_decide
theorem ok_5_1 : (mkDest 5 1).ok = true := by native_decide
theorem ok_5_2 : (mkDest 5 2).ok = true := by native_decide
theorem ok_5_3 : (mkDest 5 3).ok = true := by native_decide
theorem ok_5_4 : (mkDest 5 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
