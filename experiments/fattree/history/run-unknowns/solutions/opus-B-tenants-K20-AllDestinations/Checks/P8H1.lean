import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_8_5 : (mkDest 8 5).ok = true := by native_decide
theorem ok_8_6 : (mkDest 8 6).ok = true := by native_decide
theorem ok_8_7 : (mkDest 8 7).ok = true := by native_decide
theorem ok_8_8 : (mkDest 8 8).ok = true := by native_decide
theorem ok_8_9 : (mkDest 8 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
