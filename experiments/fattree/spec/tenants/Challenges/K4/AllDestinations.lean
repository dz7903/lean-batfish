import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Every edge router reaches every server subnet (4 pods)

The property to prove, for the fat tree with 4 pods: whichever edge router `edge<p>_<x>` the
destination belongs to (8 of them), every edge router ends up with a route to it. The
requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Tenants.K4

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 4) (hx : x < 2) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  sorry

end FatTree.Tenants.K4
