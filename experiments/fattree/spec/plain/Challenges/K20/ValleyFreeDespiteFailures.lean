import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# VF. Edge routers keep valley-free paths to the destination when links fail (20 pods, policy `plain`)

The property to prove, for the fat tree with 20 pods under the policy `plain`. With 20 pods, any 9 links may fail.
Its requirement is in `experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures`.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  sorry

end FatTree.Plain.K20
