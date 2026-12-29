import experiments.fattree.spec.regions.k12.Model
import experiments.fattree.spec.Properties.External

/-!
# Every branch router reaches an external prefix (12 regions)

The property to prove, for the network with 12 regions: whichever prefix outside it the WAN
announces at every gateway, over whichever AS paths of one class, every branch router ends up with a
route to it.
The requirement is in `experiments.fattree.spec.Properties.External`.
-/

namespace Company.Regions.K12

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 6) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  sorry

end Company.Regions.K12
