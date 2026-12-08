import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# VF. Edge routers keep valley-free paths to the destination when links fail (4 pods, policy `plain`)

The property to prove, for the fat tree with 4 pods under the policy `plain`. With 4 pods, any 1 link may fail.
Its requirement is in `experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures`.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  sorry

end FatTree.Plain.K4
