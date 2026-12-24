import experiments.fattree.runs.trial.Defs

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree

theorem blockCheck_ok : N.routers.all (N.blockRouterCheck blk U menu0) = true := by native_decide

end FatTreeTrial
