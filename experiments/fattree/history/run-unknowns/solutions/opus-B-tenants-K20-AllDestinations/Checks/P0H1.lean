import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_0_5 : (mkDest 0 5).ok = true := by native_decide
theorem ok_0_6 : (mkDest 0 6).ok = true := by native_decide
theorem ok_0_7 : (mkDest 0 7).ok = true := by native_decide
theorem ok_0_8 : (mkDest 0 8).ok = true := by native_decide
theorem ok_0_9 : (mkDest 0 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
