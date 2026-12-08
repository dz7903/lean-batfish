import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# VF. Edge routers reach the destination along valley-free paths when links fail, whatever comes from outside (12 pods, policy `open`)

The property to prove, for the fat tree with 12 pods under the policy `open`. With 12 pods, any 5 links may fail.
Its requirement is in `experiments.fattree.spec.Properties.ValleyFreeDespiteFailures`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  sorry

end FatTree.Open.K12
