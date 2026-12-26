import experiments.fattree.runs.trial.Vc15

/-! The verification conditions of the links of category 16 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table16 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 16))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc16 : table16 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
