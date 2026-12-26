import experiments.fattree.runs.trial.StepOk2
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Tenants

/-!
# The checks on the fat tree with 40 pods, by computation
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model

theorem net_ok : netOk FatTree.Exits.K40.network = true := by native_decide

theorem steps_ok : stepsOk FatTree.Exits.K40.network = true := by native_decide

theorem all_ok : tenantSets.all (allOk FatTree.Exits.K40.network) = true := by native_decide

end FatTree.Exits.K40.Sol
