import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of every BGP link, by the SMT solver (`link_classes`)
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
link_classes table_vc : table unfolding [down, Pre, Post, Err, P, PIn, POrig, Lab.src, Lab.dst,
  Lab.kind]

end FatTree.Irregular.K20.Sol
