import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# VF for the fat tree with 40 pods, policy `plain`

By the CB-graph of `experiments.fattree.runs.trial.Graph` (`FatTreeVF.graph`), through
`SystemCBGraph.eventuallyStable_chains` (in `FatTreeVF.vf_generic`). The facts about this
network are checked by computation: the per-router checks (`netCheck`), that updates never fail
(`Network.stepCheck`), and 20 link-disjoint chains to every edge router (`chainsCheck`).
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model FatTreeVF

theorem origin_lt : 1200 < network.size := by native_decide

/-- `edge0_0`. -/
def origin : Fin network.size := ⟨1200, origin_lt⟩

theorem origin_host : network.find? "edge0_0" = some origin := by native_decide

theorem net_check : netCheck network origin = true := by native_decide

theorem step_check : network.stepCheck = true := by native_decide

theorem chains_check : chainsCheck network origin 19 = true := by native_decide

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) :=
  vf_generic network origin net_check step_check 19 chains_check F hF hk

end FatTree.Plain.K40
