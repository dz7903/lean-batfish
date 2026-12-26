import experiments.fattree.runs.trial.Vc22

/-! The verification conditions of the links of category 23 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table23 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 23))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc23 : table23 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
