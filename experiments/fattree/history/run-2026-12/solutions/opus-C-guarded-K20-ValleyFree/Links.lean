import experiments.fattree.runs.trial.Iface

/-! # The verification conditions of the links, by the SMT solver -/

namespace FatTree.Guarded.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxHeartbeats 0

link_classes keepOk : keepTable unfolding [tableOf, Lbl.pre, Lbl.post, Lbl.err, PB, PR, PN, NoStop, DOWN]

link_classes delOk : delTable unfolding [tableOf, Lbl.pre, Lbl.post, Lbl.err, PB, PR, PN, NoStop, DOWN]

end FatTree.Guarded.K20.Sol
