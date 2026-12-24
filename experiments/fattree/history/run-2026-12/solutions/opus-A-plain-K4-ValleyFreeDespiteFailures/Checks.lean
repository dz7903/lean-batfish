import experiments.fattree.runs.trial.Defs

/-! The facts about the network checked by evaluation. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem fwd_ok : network.routers.all fwdRouterB = true := by native_decide

theorem block_ok : network.routers.all (network.blockRouterCheck blk U (fun _ _ => #[])) = true := by
  native_decide

theorem routers_ok : (List.finRange network.size).all routerB = true := by native_decide

theorem origin_ok : originB = true := by native_decide

theorem rob_ok : robOk [] = true ∧
    (List.finRange network.size).all (fun a => (List.finRange network.size).all fun b =>
      robOk [(a, b)]) = true := by native_decide

end FatTree.Plain.K4.Sol
