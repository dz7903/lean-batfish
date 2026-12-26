import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_4_0 : (mkDest 4 0).ok = true := by native_decide
theorem ok_4_1 : (mkDest 4 1).ok = true := by native_decide
theorem ok_4_2 : (mkDest 4 2).ok = true := by native_decide
theorem ok_4_3 : (mkDest 4 3).ok = true := by native_decide
theorem ok_4_4 : (mkDest 4 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
