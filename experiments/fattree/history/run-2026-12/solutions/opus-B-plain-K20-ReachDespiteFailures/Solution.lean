import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 20 pods, policy `plain`

By the CB-graph of `FatTreeRF.graph` (`Graph.lean`): every edge router's predicate `sel` ends
10 link-disjoint chains, so `SystemCBGraph.eventuallyStable_chains` gives the property when
any 9 links fail. The network-specific facts are checked by computation.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  FatTreeRF.reach_of_checks network (FatTreeRF.mkCtx network) (by native_decide)
    (by native_decide) 9 (by native_decide) F hF hk

end FatTree.Plain.K20
