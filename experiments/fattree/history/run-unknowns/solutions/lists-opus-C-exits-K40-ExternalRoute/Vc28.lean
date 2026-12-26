import experiments.fattree.runs.trial.Vc27

/-! The verification conditions of the links of category 28 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table28 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 28))

set_option maxHeartbeats 0 in
set_option trace.smt.classes true in
link_classes vc28 : table28 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
