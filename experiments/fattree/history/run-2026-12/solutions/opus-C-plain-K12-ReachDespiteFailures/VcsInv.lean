import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links (interfaces kept), by the SMT solver
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 0
set_option crush.timeout 150

link_classes invOk : invTable unfolding [IfaceB]

end FatTree.Plain.K12.Sol
