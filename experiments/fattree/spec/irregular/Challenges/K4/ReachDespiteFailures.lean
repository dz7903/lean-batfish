import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# RF. Every edge router reaches the destination when links fail (4 pods, policy `irregular`)

The property to prove, for the fat tree with 4 pods under the policy `irregular`. With 4 pods, any 1 link may fail.
Its requirement is in `experiments.fattree.spec.Properties.ReachDespiteFailures`.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  sorry

end FatTree.Irregular.K4
