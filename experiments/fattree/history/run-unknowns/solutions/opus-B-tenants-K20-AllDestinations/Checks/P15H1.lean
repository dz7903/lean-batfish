import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_15_5 : (mkDest 15 5).ok = true := by native_decide
theorem ok_15_6 : (mkDest 15 6).ok = true := by native_decide
theorem ok_15_7 : (mkDest 15 7).ok = true := by native_decide
theorem ok_15_8 : (mkDest 15 8).ok = true := by native_decide
theorem ok_15_9 : (mkDest 15 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
