import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links from `edge0_0`

`link_classes` proves the condition of each link from `edge0_0` (its BGP sessions with the
aggregation routers of pod 0, and the direct exports of its main-RIB routes over them), one class
per residual (`smt.classes.ids` off: the identifiers of the routers stay as they are), with the
SMT solver.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option smt.classes.ids false in
set_option crush.timeout 60 in
link_classes tableE_vc : tableE unfolding [containsAs_nil, down, table, PT, PR, Post, Err,
  Label.deliver, Label.src, Label.dst, delivers]

end FatTree.Irregular.K12.Sol
