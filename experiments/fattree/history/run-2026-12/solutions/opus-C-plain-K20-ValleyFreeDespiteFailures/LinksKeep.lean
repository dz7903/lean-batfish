import experiments.fattree.runs.trial.Defs

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 4000000
link_classes keep_vc : keepTable unfolding [IfaceB, IfaceFrom, Learned, Role.d, Role.re]

end FatTree.Plain.K20.Sol
