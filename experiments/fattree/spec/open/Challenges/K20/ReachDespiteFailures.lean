import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures

/-!
# RF. Every edge router reaches the destination when links fail, whatever comes from outside (20 pods, policy `open`)

The property to prove, for the fat tree with 20 pods under the policy `open`. With 20 pods, any 9 links may fail.
Its requirement is in `experiments.fattree.spec.Properties.ReachOriginDespiteFailures`.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  sorry

end FatTree.Open.K20
