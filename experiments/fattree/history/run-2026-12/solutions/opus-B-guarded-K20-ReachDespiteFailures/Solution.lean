import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Data

/-!
# RF for the fat tree with 20 pods, policy `guarded`, by a converges-before graph

The CB-graph of `FatTree.Trial.graph` (predicates `conn` and `dst` per router, invariant
`KeepsBlock` with the route sets `FatTree.Trial.K20.U`), its checks computed on the network
(`FatTree.Trial.allChecks`, by `native_decide`), and the conclusion from
`SystemCBGraph.eventuallyStable_chains` with 10 link-disjoint chains to every edge router
(`FatTree.Trial.reach_of_checks`).
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem origin_lt : 300 < network.size := by native_decide

theorem checks : FatTree.Trial.allChecks network FatTree.Trial.K20.U
    (FatTree.Trial.K20.origin origin_lt) 9 = true := by native_decide

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  FatTree.Trial.reach_of_allChecks checks F hF hk

end FatTree.Guarded.K20
