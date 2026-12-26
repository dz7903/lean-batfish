import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_2_0 : (mkDest 2 0).ok = true := by native_decide
theorem ok_2_1 : (mkDest 2 1).ok = true := by native_decide
theorem ok_2_2 : (mkDest 2 2).ok = true := by native_decide
theorem ok_2_3 : (mkDest 2 3).ok = true := by native_decide
theorem ok_2_4 : (mkDest 2 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
