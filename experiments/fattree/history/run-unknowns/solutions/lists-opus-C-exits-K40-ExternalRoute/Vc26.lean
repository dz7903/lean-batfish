import experiments.fattree.runs.trial.Vc25

/-! The verification conditions of the links of category 26 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table26 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 26))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc26 : table26 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
