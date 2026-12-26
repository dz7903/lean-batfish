import experiments.fattree.runs.trial.X0

/-! The verification conditions of the links of category 2 of the second table (`Lbl2.cat`),
proved by the solver. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

def table2_2 : LinkTable Lbl2 := table2Of (allLinks2.filter (·.label.cat == 2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option crush.timeout 40 in
set_option trace.smt.classes true in
link_classes vcx2 : table2_2 unfolding [table2Of, NoneOf, cTenL, XPre, XPost, XErr, Shape, NoMarks,
  PathOk, cTen, cDown, cExt, lCore, lAggr, lBad, lFab, lCoreAs, lDigits4, lDigit, lDelim]

end FatTree.Exits.K40.Sol
