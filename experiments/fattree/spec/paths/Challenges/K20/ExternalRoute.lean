import experiments.fattree.spec.paths.k20.Model
import experiments.fattree.spec.Properties.External

/-!
# Every edge router reaches an external prefix (20 pods)

The property to prove, for the fat tree with 20 pods: whichever prefix outside the fabric the WAN
announces at every core, over whichever AS paths of one class, every edge router ends up with a
route to it.
The requirement is in `experiments.fattree.spec.Properties.External`.
-/

namespace FatTree.Paths.K20

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  sorry

end FatTree.Paths.K20
