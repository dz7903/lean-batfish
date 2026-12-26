import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_5_5 : (mkDest 5 5).ok = true := by native_decide
theorem ok_5_6 : (mkDest 5 6).ok = true := by native_decide
theorem ok_5_7 : (mkDest 5 7).ok = true := by native_decide
theorem ok_5_8 : (mkDest 5 8).ok = true := by native_decide
theorem ok_5_9 : (mkDest 5 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
