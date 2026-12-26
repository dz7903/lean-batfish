import experiments.fattree.spec.tenants.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Stable

/-!
# Every edge router reaches every server subnet (4 pods)

For each destination `edge<p>_<x>` (router `12 + 2p + x`), the CB-graph of `Stable.lean`, whose
data (`Dest.make`: the routes each router may hold for the destination, and the CB-edges) and
verification conditions (`checkB`) are computed, gives eventual stability through
`SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Trial.K4

open LeanBatfish LeanBatfish.Model FatTree.Tenants.K4

/-- The destination of `edge<p>_<x>`, router `12 + 2p + x`. -/
def dest (p x : Nat) : Dest network := Dest.make network (serverSubnet p x) (12 + 2 * p + x)

theorem checks : ∀ p < 4, ∀ x < 2, checkB (dest p x) = true := by native_decide

end FatTree.Trial.K4

namespace FatTree.Tenants.K4

open LeanBatfish LeanBatfish.Model

theorem all_destinations (p x : Nat) (hp : p < 4) (hx : x < 2) :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network (serverSubnet p x)) :=
  FatTree.Trial.stable (FatTree.Trial.K4.dest p x) (FatTree.Trial.K4.checks p hp x hx)

end FatTree.Tenants.K4
