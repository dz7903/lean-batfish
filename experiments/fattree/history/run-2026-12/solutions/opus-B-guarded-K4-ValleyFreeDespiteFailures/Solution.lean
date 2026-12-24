import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 4 pods, policy `guarded`

By the converged-before graph `FatTree.Guarded.K4.Trial.graph` (see `Proof.lean` and `NOTES.md`),
through `SystemCBGraph.eventuallyStable_chains`.
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Trial.main F hF hk

end FatTree.Guarded.K4
