import experiments.fattree.runs.trial.Special

/-! # The checks by computation that do not depend on the destination -/

namespace FatTree.Tenants.K4.Sol

theorem net_ok : netCheck = true := by native_decide
theorem pol_ok : polCheck = true := by native_decide
theorem bridge_ok : bridgeCheck = true := by native_decide
theorem sess_ok : sessCheck = true := by native_decide

end FatTree.Tenants.K4.Sol
