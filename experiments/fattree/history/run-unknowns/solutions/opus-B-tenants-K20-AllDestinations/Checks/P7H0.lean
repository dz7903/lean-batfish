import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_7_0 : (mkDest 7 0).ok = true := by native_decide
theorem ok_7_1 : (mkDest 7 1).ok = true := by native_decide
theorem ok_7_2 : (mkDest 7 2).ok = true := by native_decide
theorem ok_7_3 : (mkDest 7 3).ok = true := by native_decide
theorem ok_7_4 : (mkDest 7 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
