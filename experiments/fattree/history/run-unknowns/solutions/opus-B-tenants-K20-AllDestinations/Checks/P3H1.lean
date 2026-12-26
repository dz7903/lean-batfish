import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_3_5 : (mkDest 3 5).ok = true := by native_decide
theorem ok_3_6 : (mkDest 3 6).ok = true := by native_decide
theorem ok_3_7 : (mkDest 3 7).ok = true := by native_decide
theorem ok_3_8 : (mkDest 3 8).ok = true := by native_decide
theorem ok_3_9 : (mkDest 3 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
