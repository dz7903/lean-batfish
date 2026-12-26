import experiments.fattree.runs.trial.Data

namespace FatTree.Tenants.K20.Trial

theorem ok_2_5 : (mkDest 2 5).ok = true := by native_decide
theorem ok_2_6 : (mkDest 2 6).ok = true := by native_decide
theorem ok_2_7 : (mkDest 2 7).ok = true := by native_decide
theorem ok_2_8 : (mkDest 2 8).ok = true := by native_decide
theorem ok_2_9 : (mkDest 2 9).ok = true := by native_decide

end FatTree.Tenants.K20.Trial
