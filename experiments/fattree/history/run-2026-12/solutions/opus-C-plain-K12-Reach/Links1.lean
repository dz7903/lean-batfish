import experiments.fattree.runs.trial.Defs

/-! The verification conditions of the links of the tree of shortest paths: the transfer
delivers a shortest path. The facts about regexes are decided by `regular`, the rest by the
solver. -/

namespace FatTree.Plain.K12.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option smt.classes.checked true in
link_classes links1 : table1 unfolding [Iface, P0, Cd, Deliv, reD, len, rf, Option.getD_some]

end FatTree.Plain.K12.Trial
