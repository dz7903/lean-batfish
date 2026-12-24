import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.K40Base

/-!
# The structural checks of the fat tree with 40 pods

The topology and the configuration literals (`Checks`), and the chain certificates of the
CB-graph's connectivity (`chainsCheck`), decided by computation. None mentions a route for the
destination.
-/

set_option maxRecDepth 100000

namespace FatTree.Guarded.K40.Proof

open LeanBatfish LeanBatfish.Model FatTree.GuardedProof

theorem checks : Checks network k0 = true := by native_decide

theorem chains : chainsCheck network k0 = true := by native_decide

end FatTree.Guarded.K40.Proof
