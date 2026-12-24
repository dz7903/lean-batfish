import experiments.fattree.runs.trial.Interfaces

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model

set_option smt.classes.ids false in
link_classes deliverOk : deliverTable unfolding [Pk, P, down]

end FatTree.Guarded.K4.Proof
