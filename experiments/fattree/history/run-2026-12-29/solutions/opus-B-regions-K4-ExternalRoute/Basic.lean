import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.CBGraph.Bgp

namespace Company.Regions.K4.Trial
open LeanBatfish LeanBatfish.Model

theorem plain : network.plainBgp = true := by native_decide
theorem baseIn : network.baseIn ownBlocks = true := by native_decide

end Company.Regions.K4.Trial
