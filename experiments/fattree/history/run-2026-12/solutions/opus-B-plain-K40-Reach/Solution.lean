import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Compute

/-!
# R. Every router reaches the destination (40 pods, policy `plain`)

By the CB-graph of `FatTree.PlainReach.cbGraph`: the facts it needs about the network are
checked by evaluation (`native_decide`), with the parameters computed by
`FatTree.PlainReach.params` (distances from `edge0_0`).
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTree.PlainReach

/-- The parameters of the proof: the origin `edge0_0`, distances, parents. -/
def params : Params := FatTree.PlainReach.params network "edge0_0"

theorem params_o : params.o < network.size := by native_decide

theorem checks : allChecks network params = true := by native_decide

theorem chains : chainsCheck params params_o = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of_checks params_o checks chains

end FatTree.Plain.K40
