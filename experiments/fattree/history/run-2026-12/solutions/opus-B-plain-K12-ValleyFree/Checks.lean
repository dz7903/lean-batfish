import experiments.fattree.runs.trial.Defs

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model

theorem allOk : allOkB = true := by native_decide

theorem stepOk : N.stepCheck = true := by native_decide

end FatTree.Plain.Trial
