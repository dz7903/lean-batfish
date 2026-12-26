import experiments.fattree.runs.trial.Vc24

/-! The verification conditions of the links of category 25 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table25 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 25))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc25 : table25 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
