import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_10_0 : (mkDest 10 0).ok = true := by native_decide
theorem ok_10_1 : (mkDest 10 1).ok = true := by native_decide
theorem ok_10_2 : (mkDest 10 2).ok = true := by native_decide
theorem ok_10_3 : (mkDest 10 3).ok = true := by native_decide
theorem ok_10_4 : (mkDest 10 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
