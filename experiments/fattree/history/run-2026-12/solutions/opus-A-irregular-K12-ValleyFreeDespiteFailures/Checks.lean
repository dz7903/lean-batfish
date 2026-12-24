import experiments.fattree.runs.trial.Defs

/-! # The computed checks, by evaluation -/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model

theorem noSelfLinks_eq : noSelfLinks = true := by native_decide
theorem indexOK_eq : indexOK = true := by native_decide
theorem originOK_eq : originOK = true := by native_decide
theorem baseOK_eq : baseOK = true := by native_decide
theorem fwdOK_eq : fwdOK = true := by native_decide
theorem stepCheck_eq : N.stepCheck = true := by native_decide
theorem edgesOK_eq : edgesOK = true := by native_decide
theorem safetyOK_eq : safetyOK = true := by native_decide
theorem vfOK_eq : vfOK = true := by native_decide
theorem bgpAllOK_eq : bgpAllOK = true := by native_decide
theorem advOK_eq : advOK = true := by native_decide

end FatTree.Irregular.K12.Trial
