import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model

theorem stepCheck : network.stepCheck = true := by native_decide

end FatTree.Paths.K4.Trial
