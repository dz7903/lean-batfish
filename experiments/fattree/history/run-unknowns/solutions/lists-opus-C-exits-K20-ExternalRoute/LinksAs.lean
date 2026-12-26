import experiments.fattree.runs.trial.Defs

/-! # The links down from the cores add no AS of an edge router to the path (solver, by classes) -/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxRecDepth 100000

link_classes asVc : asTable unfolding [LPre, LPost, LErr, BaseI, NoASI, NoAS, downC, extC, noExpC, noAdvC]

end FatTree.Exits.K20.Proof
