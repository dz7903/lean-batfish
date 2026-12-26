import experiments.fattree.runs.trial.Vc23

/-! The verification conditions of the links of category 24 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table24 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 24))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc24 : table24 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
