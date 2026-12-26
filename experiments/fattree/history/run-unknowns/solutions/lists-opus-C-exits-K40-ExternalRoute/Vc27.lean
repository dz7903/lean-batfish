import experiments.fattree.runs.trial.Vc26

/-! The verification conditions of the links of category 27 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table27 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 27))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc27 : table27 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
