import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Check

/-!
# R. Every router reaches the destination (12 pods, policy `plain`)

The generic argument (`Trial.main`) applies to the fat tree: the facts it needs are checked by
evaluation. `edge0_0` is router 108.
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

theorem c_links : Trial.AllLinks network 108 := by native_decide
theorem c_routers : Trial.AllRouters network 108 := by native_decide
theorem c_near : Trial.Near network 108 := by native_decide
theorem c_dist : Trial.DistOK network 108 := by native_decide
theorem c_dzero : Trial.DZero network 108 := by native_decide
theorem c_ipinj : Trial.IpInj network := by native_decide
theorem c_own : Trial.OwnOK network 108 (Trial.ownOf network 108) := by native_decide
theorem c_step : network.stepCheck = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Trial.main (Trial.hyp_of network 108 _ c_links c_routers c_near c_dist c_dzero c_ipinj c_own
    c_step)

end FatTree.Plain.K12
