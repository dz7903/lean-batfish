import experiments.fattree.runs.trial.Vc16

/-! The verification conditions of the links of category 17 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table17 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 17))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc17 : table17 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
