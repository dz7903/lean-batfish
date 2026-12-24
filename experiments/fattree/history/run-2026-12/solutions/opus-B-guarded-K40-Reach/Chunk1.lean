import experiments.fattree.runs.trial.Table

/-! Checks of the routers 80, ..., 159 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk1 : FatTree.ReachCB.chunkB network reachTable 80 160 = true := by
  native_decide

end FatTree.Guarded.K40
