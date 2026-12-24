import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Routes

/-!
# R for the fat tree with 20 pods under the policy `open`

The CB-graph of `Graph.lean` (`FatTreeTrial.cbGraph`), for this network: the routes for the
destination each router may hold (`FatTreeTrial.routesOf`), `edge0_0` (router 300), and the
checks of `Checks.lean`, computed (`native_decide`). The conclusion is the CB-graph's
`SystemCBGraph.eventuallyStable` (in `FatTreeTrial.reach_of_checks`).
-/

namespace FatTreeTrial.K20

open LeanBatfish LeanBatfish.Model FatTree.Open.K20

/-- The routes for the destination each router may hold. -/
def routes : Array (Array Route) := routesOf network

/-- `edge0_0`, which originates the destination. -/
def e0 : Fin network.size := ⟨300, by native_decide⟩

set_option maxRecDepth 100000 in
theorem checks : allChecks network routes e0 8 = true := by native_decide

end FatTreeTrial.K20

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) :=
  FatTreeTrial.reach_of_checks FatTreeTrial.K20.checks

end FatTree.Open.K20
