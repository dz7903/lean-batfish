import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_12_5 : (mkDest 12 5).ok = true := by native_decide
theorem ok_12_6 : (mkDest 12 6).ok = true := by native_decide
theorem ok_12_7 : (mkDest 12 7).ok = true := by native_decide
theorem ok_12_8 : (mkDest 12 8).ok = true := by native_decide
theorem ok_12_9 : (mkDest 12 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
