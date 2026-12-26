import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_1_5 : (mkDest 1 5).ok = true := by native_decide
theorem ok_1_6 : (mkDest 1 6).ok = true := by native_decide
theorem ok_1_7 : (mkDest 1 7).ok = true := by native_decide
theorem ok_1_8 : (mkDest 1 8).ok = true := by native_decide
theorem ok_1_9 : (mkDest 1 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
