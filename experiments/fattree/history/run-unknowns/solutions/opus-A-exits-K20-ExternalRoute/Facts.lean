import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.runs.trial.NetChecks
import experiments.fattree.runs.trial.StepOk2

/-! The checks hold of the fat tree with 20 pods (evaluated). -/

namespace FatTree.Proof

theorem net_ok : netCheck FatTree.Exits.K20.network = true := by native_decide

end FatTree.Proof

namespace FatTree.Proof

theorem step_check : FatTree.Exits.K20.network.stepCheckV2 = true := by native_decide

end FatTree.Proof
