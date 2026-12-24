import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 4 pods under the policy `open`

From the CB-graph `FatTree.Trial.G` (`Proof.lean`) by `SystemCBGraph.eventuallyStable_chains`:
every edge router's predicate ends two link-disjoint chains, so it converges whichever link
fails; the invariant says every route for the destination is one of the valley-free routes
`FatTree.Trial.U`.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  FatTree.Trial.main F hF hk

end FatTree.Open.K4
