import experiments.fattree.runs.trial.Defs

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option crush.timeout 20 in
set_option maxHeartbeats 4000000 in
link_classes links_vc : table unfolding [Lbl.Pre, Lbl.Post, Lbl.Err, I, J, JE00, Attrs, Sendable, down]

end FatTree.Guarded.K4.Proof
