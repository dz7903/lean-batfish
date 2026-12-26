import experiments.fattree.runs.trial.Defs

/-! # The links up: a route that went down is not sent up (solver, by classes) -/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000

link_classes upVc : upTable unfolding [LPre, LPost, LErr, BaseI, downC, extC, noExpC, noAdvC]

end FatTree.Exits.K20.Proof
