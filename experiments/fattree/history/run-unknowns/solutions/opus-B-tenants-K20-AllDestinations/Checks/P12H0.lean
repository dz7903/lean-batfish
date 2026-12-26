import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_12_0 : (mkDest 12 0).ok = true := by native_decide
theorem ok_12_1 : (mkDest 12 1).ok = true := by native_decide
theorem ok_12_2 : (mkDest 12 2).ok = true := by native_decide
theorem ok_12_3 : (mkDest 12 3).ok = true := by native_decide
theorem ok_12_4 : (mkDest 12 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
