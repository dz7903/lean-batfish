import experiments.fattree.runs.trial.Iface

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option crush.timeout 60 in
set_option maxHeartbeats 0 in
link_classes deliv_links : delivTable unfolding [PreOf, BgpIface, Wellknown, MainIface, AttrOk, down]

end FatTree.Open.K12.Trial
