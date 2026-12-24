import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of all the links, by the SMT solver
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 4000000 in
link_classes table_vc : table unfolding [Label.Pre, Label.Post, Label.Err, BIface, AttrOk, down,
  or_false, false_or, true_or, or_true]

end FatTree.Irregular.K12.VF
