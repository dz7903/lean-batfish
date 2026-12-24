import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (12 pods, policy `irregular`)

The proof is a converges-before graph (`Trial.graph`, a `SystemCBGraph`), whose conditions are
proved in `Proof.lean` from checks computed on the network (`Trial.allOk`, in `Checks.lean`).
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

/-- The checks of `Checks.lean` pass on the network. -/
theorem allOk_true : Trial.allOk = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Trial.reachOfOk allOk_true

end FatTree.Irregular.K12
