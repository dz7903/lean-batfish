import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links, by the SMT solver
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 4000000 in
set_option crush.timeout 30 in
set_option smt.classes.ids false in
link_classes links_ok : table unfolding [table, Pre, Post, Err, Iface, DOWN, FatTree.dst, false_or,
  or_false, false_implies, implies_true, Option.isSome_some, Option.isSome_none]

end FatTree.Guarded.K4.Proof
