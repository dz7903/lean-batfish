import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_6_0 : (mkDest 6 0).ok = true := by native_decide
theorem ok_6_1 : (mkDest 6 1).ok = true := by native_decide
theorem ok_6_2 : (mkDest 6 2).ok = true := by native_decide
theorem ok_6_3 : (mkDest 6 3).ok = true := by native_decide
theorem ok_6_4 : (mkDest 6 4).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
