import experiments.fattree.runs.trial.Defs

/-! # The links down keep the interface, for tenant 5 (solver, by classes) -/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000

link_classes keepVc5 : keepTable5 unfolding [keepTable, LPre, LPost, LErr, BaseI, TenI, tc, downC, extC, noExpC, noAdvC]

end FatTree.Exits.K20.Proof
