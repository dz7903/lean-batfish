import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.KData
import experiments.fattree.runs.trial.Proofs

/-!
# V for the fat tree with 20 pods, policy `guarded`

The CB-graph of `Proofs.lean` (`Trial.cbGraph`), on the data of `KData.lean`, whose checks
pass by computation; the conclusion is `SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

/-- The checks of the CB-graph pass, with `edge0_0` (router 300) as origin. -/
theorem Trial.checks : Trial.allChecksAt network Trial.data 300 8 = true := by
  native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  obtain ⟨_, h⟩ := Trial.allChecksAt_spec Trial.checks
  exact Trial.valley_free_of h

end FatTree.Guarded.K20
