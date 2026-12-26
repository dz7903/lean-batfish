import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_4_5 : (mkDest 4 5).ok = true := by native_decide
theorem ok_4_6 : (mkDest 4 6).ok = true := by native_decide
theorem ok_4_7 : (mkDest 4 7).ok = true := by native_decide
theorem ok_4_8 : (mkDest 4 8).ok = true := by native_decide
theorem ok_4_9 : (mkDest 4 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
