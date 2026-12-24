import experiments.fattree.runs.trial.Defs

/-!
# The checks of the proof, evaluated
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem chk_block : network.routers.all (fun r => network.blockRouterCheck blk U menu r) = true := by
  native_decide

theorem chk_step : network.stepCheck = true := by native_decide

theorem chk_fwd : network.routers.all fwdRouterB = true := by native_decide

theorem chk_cfg : network.routers.all (fun r => r.config.exportBgpFromBgpRib &&
    (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false)) = true := by
  native_decide

theorem chk_vf : (List.finRange network.size).all
    (fun i => (U i.val).all fun r => !blk r.network || vfB i r) = true := by native_decide

theorem chk_index : (List.finRange network.size).all
    (fun i => (network.routers.getD i.val default).index == i.val) = true := by native_decide

theorem chk_noself : (List.finRange network.size).all
    (fun i => (network.routers.getD i.val default).bgpLinks.all fun l => l.sender != i.val) = true := by
  native_decide

theorem chk_chains : targets.all (fun t => chainsOk roots edges 5 t.1 t.2 (cert t)) = true := by
  native_decide

theorem chk_origin : originOk = true := by native_decide

theorem chk_originConn : (connOf origin).any (fun c => c.network == dst) = true := by native_decide

end FatTree.Guarded.K12.Proof
