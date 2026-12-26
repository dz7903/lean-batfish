import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_16_5 : (mkDest 16 5).ok = true := by native_decide
theorem ok_16_6 : (mkDest 16 6).ok = true := by native_decide
theorem ok_16_7 : (mkDest 16 7).ok = true := by native_decide
theorem ok_16_8 : (mkDest 16 8).ok = true := by native_decide
theorem ok_16_9 : (mkDest 16 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
