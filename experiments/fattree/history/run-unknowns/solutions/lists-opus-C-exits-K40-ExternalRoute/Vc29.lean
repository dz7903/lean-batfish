import experiments.fattree.runs.trial.Vc28

/-! The verification conditions of the links of category 29 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table29 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 29))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc29 : table29 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
