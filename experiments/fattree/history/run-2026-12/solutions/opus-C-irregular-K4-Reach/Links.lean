import experiments.fattree.runs.trial.Defs

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

set_option crush.timeout 60 in
link_classes keep_ok : keepTable unfolding [keepTable, BgpOf, BgpWith, ConnOf, down]

set_option crush.timeout 60 in
link_classes deliver_ok : deliverTable unfolding [deliverTable, BgpOf, BgpWith, ConnOf, down]

end FatTree.Irregular.K4.Trial
