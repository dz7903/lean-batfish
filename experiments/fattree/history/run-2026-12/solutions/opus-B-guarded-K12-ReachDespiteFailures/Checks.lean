import experiments.fattree.runs.trial.Data

/-! # The checks of `Data`, by evaluation -/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem routers_ok : (List.range 180).all routerB = true := by native_decide

theorem orig_ok : origB = true := by native_decide

theorem edges_ok : edgesB = true := by native_decide

theorem chains_ok : chainsB = true := by native_decide

end FatTree.Guarded.K12.Sol
