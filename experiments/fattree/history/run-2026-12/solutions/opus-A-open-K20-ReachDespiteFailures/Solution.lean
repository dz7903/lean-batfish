import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Final

/-!
# RF for the fat tree with 20 pods under the policy `open`

See `NOTES.md` for the argument. The facts about the concrete network are computed
(`native_decide`); everything else is proved for a generic network (`Trial.main_generic`).
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

namespace Trial

theorem f_step : network.stepCheck = true := by native_decide

theorem f_idx : (List.range network.routers.size).all
    (fun i => (network.routers[i]?.map (·.index)) == some i) = true := by native_decide

theorem f_block : network.routers.all (network.blockRouterCheck dstB U (fun _ _ => #[])) = true := by
  native_decide

theorem f_wan : network.routers.all
    (fun r => r.externalPeers.all fun e => wanOk r.config e.2 FatTree.dst) = true := by
  native_decide

theorem f_root : root < network.size := by native_decide

theorem f_rootB : rootB network U root = true := by native_decide

theorem f_par : (List.range 10).all (fun j => (List.range network.size).all fun v =>
    (parent network j v).isNone || parentOk network U j v) = true := by native_decide

theorem f_cov : (List.range 10).all (fun j => (List.range network.size).all fun v =>
    !(host network v).startsWith "edge" || v == root || (parent network j v).isSome) = true := by
  native_decide

theorem f_planes : (List.range network.size).all (fun a => (network.routers[a]?.map fun r =>
    r.bgpLinks.all fun l => planeOf network a l.sender < 10 && l.sender != a).getD true) = true := by
  native_decide

theorem f_orig : (List.range network.size).all
    (fun i => (U i).all fun r => !dstB r.network || fromOriginB r) = true := by
  native_decide

end Trial

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) :=
  Trial.main_generic network Trial.U Trial.f_step Trial.f_idx Trial.f_block Trial.f_wan
    Trial.f_root Trial.f_rootB Trial.f_par Trial.f_cov Trial.f_planes Trial.f_orig F hF hk

end FatTree.Open.K20
