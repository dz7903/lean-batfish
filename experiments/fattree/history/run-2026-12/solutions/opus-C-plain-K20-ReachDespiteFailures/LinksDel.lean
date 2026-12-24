import experiments.fattree.runs.trial.Iface

/-!
# The deliveries along shortest paths, by the SMT solver

`link_classes` in its checked mode: the facts about the renderings of AS paths are decided by
`regular`, the rest by the solver.
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option smt.classes.checked true in
link_classes delVcs : tableDel unfolding [Pre, Post, Err, Iface, Iface0, Orig, IfaceD, Sel, SelD,
  PathOk, Nat.reduceEqDiff, Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false, or_false,
  false_or, or_true, true_or]

end FatTree.Plain.K20.Trial
