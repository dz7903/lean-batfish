import experiments.fattree.runs.trial.Iface

/-!
# The verification conditions of all the links, by the SMT solver
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
link_classes linkVcs : table unfolding [Pre, Post, Err, Iface, Iface0, Orig, IfaceD, Sel, SelD,
  PathOk, Nat.reduceEqDiff, Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false, or_false,
  false_or, or_true, true_or]

end FatTree.Plain.K20.Trial
