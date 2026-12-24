import experiments.fattree.runs.trial.Defs

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree FatTree.Irregular.K4

theorem checkIndex_ok : checkIndex = true := by native_decide
theorem checkBlock_ok : checkBlock = true := by native_decide
theorem checkFwd_ok : checkFwd = true := by native_decide
theorem checkNoSelfLink_ok : checkNoSelfLink = true := by native_decide
theorem checkBgp_ok : checkBgp = true := by native_decide
theorem checkOthers_ok : checkOthers = true := by native_decide
theorem checkOrig_ok : checkOrig = true := by native_decide
theorem checkOwn_ok : checkOwn = true := by native_decide
theorem checkReach_ok : checkReach = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide

end FatTreeTrial
