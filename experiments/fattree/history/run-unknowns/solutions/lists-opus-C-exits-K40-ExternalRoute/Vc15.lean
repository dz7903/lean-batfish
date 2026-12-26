import experiments.fattree.runs.trial.Vc14

/-! The verification conditions of the links of category 15 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table15 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 15))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc15 : table15 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
