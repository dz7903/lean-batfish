import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_0_0 : (mkDest 0 0).ok = true := by native_decide
theorem ok_0_1 : (mkDest 0 1).ok = true := by native_decide
theorem ok_0_2 : (mkDest 0 2).ok = true := by native_decide
theorem ok_0_3 : (mkDest 0 3).ok = true := by native_decide
theorem ok_0_4 : (mkDest 0 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
