import experiments.fattree.runs.trial.Defs

/-!
# The computed facts, by `native_decide`
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem size_eq : network.size = 20 := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem indexCheck_ok : indexCheck = true := by native_decide
theorem blockCheck_ok : blockCheck = true := by native_decide
theorem fwdCheck_ok : fwdCheck = true := by native_decide
theorem bgpCheck_ok : bgpCheck = true := by native_decide
theorem edgeLinksCheck_ok : edgeLinksCheck = true := by native_decide
theorem nhCheck_ok : nhCheck = true := by native_decide
theorem originU_ok : originU = true := by native_decide
theorem originRoutes_ok : originRoutes = true := by native_decide
theorem originSets_ok : originSets = true := by native_decide
theorem originRouter_ok : originRouter = true := by native_decide
theorem originRedistCheck_ok : originRedistCheck = true := by native_decide
theorem valleyCheck_ok : valleyCheck = true := by native_decide
theorem connCheck_ok : connCheck = true := by native_decide

end FatTree.Plain.K4.Sol
