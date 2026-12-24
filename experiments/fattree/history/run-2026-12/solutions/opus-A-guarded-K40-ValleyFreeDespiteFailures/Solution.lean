import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Inst

/-!
# VF for the fat tree with 40 pods, policy `guarded`

`main_generic` (in `Main.lean`) proves the requirement for any network that passes the checks
(`Facts`); `checkTop` computes them for this network, with `Ut`, the routes for the
destination each router can hold, computed as a closure (`Checks.lean`).
-/

namespace FatTree.Trial.K40

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checks_pass : checkTop FatTree.Guarded.K40.network Ut = true := by native_decide

end FatTree.Trial.K40

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  obtain ⟨_, hf⟩ := FatTree.Trial.K40.facts_of_top FatTree.Trial.K40.checks_pass
  exact FatTree.Trial.K40.main_generic network _ hf F hF hk

end FatTree.Guarded.K40
