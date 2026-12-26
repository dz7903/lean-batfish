import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_16_0 : (mkDest 16 0).ok = true := by native_decide
theorem ok_16_1 : (mkDest 16 1).ok = true := by native_decide
theorem ok_16_2 : (mkDest 16 2).ok = true := by native_decide
theorem ok_16_3 : (mkDest 16 3).ok = true := by native_decide
theorem ok_16_4 : (mkDest 16 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
