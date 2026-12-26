import experiments.fattree.runs.trial.Defs

/-! The links' conditions of label kind `keepBits 2 true`, proved by the SMT solver (`link_classes`). -/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def tblB2t : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := specs (keepBits 2 true)
  Pre := Pre
  Post := Post
  Err := Err

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes tblB2tOk : tblB2t unfolding [Pre, Post, Err, Rt, CoreA, CoreB, AggrA, AggrB, EdgeA,
  cTen, edgeASes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]

end FatTree.Exits.K20.Trial
