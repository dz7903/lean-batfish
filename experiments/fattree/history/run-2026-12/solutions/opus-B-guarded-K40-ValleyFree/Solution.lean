import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V. Every router reaches the destination along a valley-free path (40 pods, policy `guarded`)

The proof is the CB-graph of `Graph.lean` (`FatTree.Trial.graph`), a `SystemCBGraph` of the
network whose conclusion is taken from `SystemCBGraph.eventuallyStable`
(`FatTree.Trial.valley_free_of_ok`). What it needs of this network, the plan of `Plan.lean`
(the routes for the destination each router may hold, the tree of CB-edges, the chains) and
the checks of every router, edge and chain, is checked by computation (`allOk`).
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

/-- The network and its plan pass every check of the CB-graph. -/
theorem allOk_plan : FatTree.Trial.allOk network (FatTree.Trial.plan network) = true := by
  native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  FatTree.Trial.valley_free_of_ok allOk_plan

end FatTree.Guarded.K40
