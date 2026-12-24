import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Main

/-!
# R. Every router reaches the destination (12 pods, policy `guarded`)

The proof: `Proof.reach_generic` (in `Main.lean`) proves the property for any network that
passes the checks of `Defs.lean`, and `Checks.lean` checks them on the fat tree by evaluation.
See `NOTES.md`.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Proof.reach_generic ⟨Proof.stepCheck_ok, Proof.structB_ok, Proof.blockB_ok, Proof.fwdB_ok,
    Proof.treeB_ok, Proof.keyB_ok, Proof.rootB_ok⟩

end FatTree.Guarded.K12
