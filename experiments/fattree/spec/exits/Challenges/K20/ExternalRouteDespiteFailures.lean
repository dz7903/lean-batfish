import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External

/-!
# Every edge router reaches an external prefix despite failures (20 pods)

The property to prove, for the fat tree with 20 pods: `ExternalRoute`, when links between routers
fail (`F`) and the WAN's announcement is missing, or comes and goes, at some cores (`W`), at most
3 of them together.
The requirement is in `experiments.fattree.spec.Properties.External`.
-/

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 3) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  sorry

end FatTree.Exits.K20
