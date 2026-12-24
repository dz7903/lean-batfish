import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the other BGP links

`link_classes` proves the condition of each link not from `edge0_0` from one condition per class
of links. Facts about the regexes of AS paths are decided by `regular` (`smt.classes.checked`);
what is left goes to the solver.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option smt.classes.checked true in
set_option crush.timeout 60 in
link_classes tableR_vc : tableR unfolding [containsAs_nil, down, table, PT, PR, Post, Err,
  Label.deliver, Label.src, Label.dst, delivers]

end FatTree.Irregular.K12.Sol
