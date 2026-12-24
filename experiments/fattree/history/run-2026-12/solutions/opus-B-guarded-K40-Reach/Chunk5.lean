import experiments.fattree.runs.trial.Table

/-! Checks of the routers 400, ..., 479 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk5 : FatTree.ReachCB.chunkB network reachTable 400 480 = true := by
  native_decide

end FatTree.Guarded.K40
