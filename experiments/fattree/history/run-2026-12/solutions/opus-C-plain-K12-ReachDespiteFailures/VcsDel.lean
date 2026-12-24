import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links one hop further from the origin, by the SMT solver

Every such link delivers a route one AS longer. Each link is a class of its own
(`smt.classes.ids false`), so that the receiver's AS, which the loop check compares with the
path, is written out.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 0
set_option crush.timeout 150
set_option smt.classes.ids false
set_option maxRecDepth 1000000

link_classes delOk : delTable unfolding [IfaceB]

end FatTree.Plain.K12.Sol
