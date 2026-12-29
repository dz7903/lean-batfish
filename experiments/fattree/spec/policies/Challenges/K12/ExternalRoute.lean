import experiments.fattree.spec.policies.k12.Model
import experiments.fattree.spec.Properties.External

/-!
# Every branch router reaches an external prefix (12 regions)

The property to prove, for the network with 12 regions: whichever prefix of a class of destinations the WAN
announces at every gateway, over whichever AS paths of one class and for whichever service, every branch
router ends up with a route to it.
The requirement is in `experiments.fattree.spec.Properties.External`.
-/

namespace Company.Policies.K12

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  sorry

end Company.Policies.K12
