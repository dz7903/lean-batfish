import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# VF for the fat tree with 12 pods, policy `open`

The proof is generic (`FatTreeProof.main_of_fullCheck`, see `NOTES.md`): a network that passes
the computed checks `FatTreeProof.fullCheck` satisfies the property. This network passes them.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem fullCheck_ok : FatTreeProof.fullCheck network = true := by native_decide

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  FatTreeProof.main_of_fullCheck fullCheck_ok F hF hk

end FatTree.Open.K12
