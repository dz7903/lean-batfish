import experiments.fattree.runs.trial.Checks

namespace FatTree.Plain.K4.Sol

theorem allLocal : allLocalB = true := by native_decide
theorem allLinks : allLinksB = true := by native_decide
theorem allChains : allChainsB = true := by native_decide
theorem stepCheck : N.stepCheck = true := by native_decide
theorem rootOk : rootB = true := by native_decide
theorem noSelf : noSelfB = true := by native_decide
theorem size_eq : N.size = 20 := by native_decide

end FatTree.Plain.K4.Sol
