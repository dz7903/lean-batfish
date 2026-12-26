import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_6_5 : (mkDest 6 5).ok = true := by native_decide
theorem ok_6_6 : (mkDest 6 6).ok = true := by native_decide
theorem ok_6_7 : (mkDest 6 7).ok = true := by native_decide
theorem ok_6_8 : (mkDest 6 8).ok = true := by native_decide
theorem ok_6_9 : (mkDest 6 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
