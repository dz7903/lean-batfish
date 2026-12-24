import experiments.fattree.runs.trial.K40Data

namespace FatTree.Guarded.K40.Sol

open FatTree.Sol

theorem block_3 : sliceOkB network U (125 * 3) 125 = true := by native_decide

end FatTree.Guarded.K40.Sol
