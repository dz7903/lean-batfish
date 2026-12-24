import experiments.fattree.runs.trial.Table

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

set_option crush.timeout 120 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes linkVcs : table unfolding [table, Pre, Post, Err, Pin, Learned, OwnE00, Exportable, down]

end FatTree.Open.K20.Sol
