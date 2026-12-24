import experiments.fattree.runs.trial.Table

/-! Checks of the routers 720, ..., 799 (see `FatTree.ReachCB.routerOkAll`). -/

namespace FatTree.Guarded.K40

theorem reach_chunk9 : FatTree.ReachCB.chunkB network reachTable 720 800 = true := by
  native_decide

end FatTree.Guarded.K40
