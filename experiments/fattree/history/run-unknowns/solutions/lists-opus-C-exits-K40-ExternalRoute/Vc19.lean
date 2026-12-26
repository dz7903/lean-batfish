import experiments.fattree.runs.trial.Vc18

/-! The verification conditions of the links of category 19 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table19 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 19))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc19 : table19 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
