import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External

/-!
# Every edge router reaches an external prefix (40 pods)

The property to prove, for the fat tree with 40 pods: whichever prefix outside the fabric the WAN
announces at every core, for whichever one or two tenants, every edge router ends up with a
route to it.
The requirement is in `experiments.fattree.spec.Properties.External`.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  sorry

end FatTree.Exits.K40
