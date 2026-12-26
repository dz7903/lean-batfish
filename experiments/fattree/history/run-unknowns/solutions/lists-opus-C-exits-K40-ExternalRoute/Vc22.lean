import experiments.fattree.runs.trial.Vc21

/-! The verification conditions of the links of category 22 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table22 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 22))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc22 : table22 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
