import experiments.fattree.runs.trial.Table

/-! Checks of the routers 0, ..., 79 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk0 : FatTree.ReachCB.chunkB network reachTable 0 80 = true := by
  native_decide

end FatTree.Guarded.K40
