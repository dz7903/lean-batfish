import experiments.fattree.runs.trial.Helpers

namespace FatTree.Plain.K4.Sol
theorem hAllA : ((List.range 5).map (· + 0)).all chkRouter = true := by native_decide
end FatTree.Plain.K4.Sol
