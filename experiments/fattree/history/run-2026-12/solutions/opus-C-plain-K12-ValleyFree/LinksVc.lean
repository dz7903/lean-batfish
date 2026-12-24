import experiments.fattree.runs.trial.Defs

/-! # The verification conditions of all the links, by the SMT solver -/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option trace.smt.classes true in
set_option maxHeartbeats 0 in
set_option crush.timeout 60 in
link_classes linksOk : table unfolding [Pre, Post, Err, Iface, Learned, shape, dist, len]

end FatTree.Plain.K12.Proof
