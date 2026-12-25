import experiments.fattree.spec.tenants.k40.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Every edge router reaches every server subnet (40 pods)

The property to prove, for the fat tree with 40 pods: whichever edge router `edge<p>_<x>` the
destination belongs to (800 of them), every edge router ends up with a route to it. The
requirement is in `experiments.fattree.spec.Properties.Reach`.
-/

namespace FatTree.Tenants.K40

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 40) (hx : x < 20) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) := by
  sorry

end FatTree.Tenants.K40
