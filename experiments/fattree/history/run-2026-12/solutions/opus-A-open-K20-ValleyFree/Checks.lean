import experiments.fattree.runs.trial.Defs

/-!
# The checks, evaluated on the fat tree with 20 pods (policy `open`)
-/

namespace FatTree.Open.K20.Trial

theorem check_basic : checkBasic network = true := by native_decide
theorem check_root : checkRoot network = true := by native_decide
theorem check_live : checkLive network = true := by native_decide
theorem check_block : checkBlock network = true := by native_decide
theorem check_vf : checkVF network = true := by native_decide

end FatTree.Open.K20.Trial
