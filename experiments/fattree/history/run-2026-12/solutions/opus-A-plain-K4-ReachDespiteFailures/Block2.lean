import experiments.fattree.runs.trial.Checks

namespace FatTree.Plain.K4.Sol

theorem block2 : ((List.range 5).all fun j => blockB (5 * 2 + j)) = true := by native_decide

end FatTree.Plain.K4.Sol
