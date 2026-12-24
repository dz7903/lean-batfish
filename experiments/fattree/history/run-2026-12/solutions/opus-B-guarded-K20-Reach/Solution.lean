import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (20 pods, policy `guarded`)

The CB-graph of `Proof.lean` (`FatTree.Guarded.K20.Trial.graph`), for the network of the
snapshot: its checks (`allB`) pass by evaluation, and the CB-graph's soundness theorem
(`SystemCBGraph.eventuallyStable`) gives the property (`reach_of`).
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

/-- The checks pass on the network, with the routes for the destination computed by
`Trial.Uarr`. -/
theorem allB_network : Trial.allB network (Trial.Uarr network) = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Trial.reach_of allB_network

end FatTree.Guarded.K20
