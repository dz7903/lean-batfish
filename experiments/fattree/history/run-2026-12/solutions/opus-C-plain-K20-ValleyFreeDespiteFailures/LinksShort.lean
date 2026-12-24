import experiments.fattree.runs.trial.Defs

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 4000000
set_option crush.backend "cvc5"
set_option crush.timeout 120
link_classes short_vc : shortTable unfolding [IfaceB, Delivers, Learned, Role.d, Role.re]

end FatTree.Plain.K20.Sol
