import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Final

/-!
# VF for the fat tree with 12 pods, policy `guarded`

The proof is a converges-before graph (`Final.lean`) whose invariant keeps the destination
within symbolic interfaces (`Iface.lean`); the conditions of the links are proved by the SMT
solver with `link_classes` (`Links.lean`), and the property is concluded by
`SystemCBGraph.eventuallyStable_chains`. See `NOTES.md`.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Trial.requirement Trial.tableVc F hF hk

end FatTree.Guarded.K12
