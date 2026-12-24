import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions of the links, by the solver
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
link_classes links_vc : table unfolding [Bmk, InS, Plain0]

end FatTree.Open.K4.Sol
