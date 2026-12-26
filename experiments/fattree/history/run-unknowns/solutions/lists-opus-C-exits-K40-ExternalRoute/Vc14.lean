import experiments.fattree.runs.trial.Links

/-! The verification conditions of the links of category 14 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table14 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 14))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc14 : table14 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
