import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_15_0 : (mkDest 15 0).ok = true := by native_decide
theorem ok_15_1 : (mkDest 15 1).ok = true := by native_decide
theorem ok_15_2 : (mkDest 15 2).ok = true := by native_decide
theorem ok_15_3 : (mkDest 15 3).ok = true := by native_decide
theorem ok_15_4 : (mkDest 15 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
