import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Every edge router reaches every server subnet (20 pods)

The property to prove, for the fat tree with 20 pods: whichever edge router `edge<p>_<x>` the
destination belongs to (200 of them), every edge router ends up with a route to it. The
requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Tenants.K20

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 20) (hx : x < 10) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  sorry

end FatTree.Tenants.K20
