import experiments.fattree.runs.trial.K40Data

namespace FatTree.Guarded.K40.Sol

open FatTree.Sol

theorem rest : restOkB network Ut tab (16 * 125) = true := by native_decide

end FatTree.Guarded.K40.Sol
