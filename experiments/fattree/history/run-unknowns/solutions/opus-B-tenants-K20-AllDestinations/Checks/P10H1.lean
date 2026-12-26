import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_10_5 : (mkDest 10 5).ok = true := by native_decide
theorem ok_10_6 : (mkDest 10 6).ok = true := by native_decide
theorem ok_10_7 : (mkDest 10 7).ok = true := by native_decide
theorem ok_10_8 : (mkDest 10 8).ok = true := by native_decide
theorem ok_10_9 : (mkDest 10 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
