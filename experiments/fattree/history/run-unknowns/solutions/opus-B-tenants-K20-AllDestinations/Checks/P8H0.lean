import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_8_0 : (mkDest 8 0).ok = true := by native_decide
theorem ok_8_1 : (mkDest 8 1).ok = true := by native_decide
theorem ok_8_2 : (mkDest 8 2).ok = true := by native_decide
theorem ok_8_3 : (mkDest 8 3).ok = true := by native_decide
theorem ok_8_4 : (mkDest 8 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
