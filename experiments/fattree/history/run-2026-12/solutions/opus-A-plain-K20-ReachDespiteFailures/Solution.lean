import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# RF. Every edge router reaches the destination when links fail (20 pods, policy `plain`)

The proof is in the other modules of this folder (see `NOTES.md`); here it is applied to the
network, with the concrete checks decided by evaluation.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Proof.reach_of_checks network Proof.allOk Proof.stepCheck_ok Proof.e00Ok Proof.pathsOk
    Proof.noSelf F hF hk

end FatTree.Plain.K20
