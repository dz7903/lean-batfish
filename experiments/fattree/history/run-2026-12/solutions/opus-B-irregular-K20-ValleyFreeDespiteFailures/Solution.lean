import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 20 pods, policy `irregular`, by a converges-before graph

The CB-graph is `FatTree.Irregular.K20.CB.graph` (see `Graph.lean`): its invariant bounds each
router's routes for the destination by the computed candidates `CB.U`, all valley-free; its
roots and edges carry the destination from `edge0_0` over the links that pass it on. The
checks on the network (`allChecks`) and the certificate of 10 link-disjoint chains to every
edge router (`chainsCheckWith`) are evaluated; `eventuallyStable_chains` concludes.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem allChecks_ok : CB.allChecks network CB.U = true := by native_decide

theorem chains_ok : CB.chainsCheckWith network (CB.roots network) (CB.edges network CB.U) 9 = true := by
  native_decide

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  CB.stable allChecks_ok chains_ok F hF hk

end FatTree.Irregular.K20
