import experiments.fattree.runs.trial.Defs

/-! # The links down deliver routes without the tenants they are closed to (solver, by classes) -/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000

link_classes deliverVc : deliverTable unfolding [LPre, LPost, LErr, BaseI, NoTenI, NoTen, NoASI, NoAS, NoExpI, tc, downC, extC, noExpC, noAdvC]

end FatTree.Exits.K20.Proof
