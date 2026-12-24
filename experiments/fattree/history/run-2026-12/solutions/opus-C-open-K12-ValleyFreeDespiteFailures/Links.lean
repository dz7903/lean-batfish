import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links, by the SMT solver

`link_classes` proves the condition of every link of `table` (`LinkTable.Vc`): what the sender
may hold (`Pre`, from its interface) crosses the link as `Post` says, within the receiver's
interface, and is delivered on the links the CB-graph uses. One solver call per class of links.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 200000 in
link_classes keeps : table unfolding [Pre, Post, Err, Gets, Iface, Std, Clean, pathsA, pathsC,
  pathsA0, pathsA1, pathsA2, pathsA3, pathsA4, pathsA5, pathsC0, pathsC1, pathsC2, pathsC3,
  pathsC4, pathsC5, pathsE0, pathsE, pathsE1, pathsE2, pathsE3, pathsE4, pathsE5, pathsE6,
  pathsE7, pathsE8, pathsE9, pathsE10, pathsE11, down]

end FatTree.Open.K12.Trial
