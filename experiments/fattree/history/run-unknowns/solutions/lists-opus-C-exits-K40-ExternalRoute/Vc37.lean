import experiments.fattree.runs.trial.Vc36

/-! The verification conditions of the links of category 37 (`Lbl.cat`), proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def table37 : LinkTable Lbl := tableOf (allLinks.filter (·.label.cat == 37))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option trace.smt.classes true in
link_classes vc37 : table37 unfolding [tableOf, KeepPre, KeepPost, KeepErr, Shape, cTen, cDown, cExt]

end FatTree.Exits.K40.Sol
