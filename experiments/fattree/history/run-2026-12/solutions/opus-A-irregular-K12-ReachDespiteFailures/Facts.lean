import experiments.fattree.runs.trial.Checks

/-!
# The checks, by evaluation
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model

theorem size_eq : network.size = 180 := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem index_ok : (List.range network.routers.size).all
    (fun i => (network.routers[i]?.map (·.index)) == some i) = true := by
  native_decide

theorem routers_ok : network.routers.all routerCheck = true := by native_decide

theorem block_ok :
    network.routers.all (fun r => network.blockRouterCheck blk U (fun _ _ => #[]) r) = true := by
  native_decide

theorem origin_ok : originCheck = true := by native_decide

theorem edges_ok : edgesCheck = true := by native_decide

end FatTree.Irregular.K12.Proof
