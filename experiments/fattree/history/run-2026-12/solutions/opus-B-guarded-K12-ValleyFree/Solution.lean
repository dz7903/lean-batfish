import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path (12 pods, policy `guarded`)

The CB-graph of `Proof.lean` (`Sol.cbGraph`), for the fat tree with 12 pods: its checks
(`Sol.checksB`) pass by computation.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

/-- The checks of the invariant, the CB-graph and the valley-free routes, by computation. -/
theorem Sol.checks_ok : Sol.checksB network Sol.e0F = true := by native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.valley_free_of Sol.checks_ok

end FatTree.Guarded.K12
