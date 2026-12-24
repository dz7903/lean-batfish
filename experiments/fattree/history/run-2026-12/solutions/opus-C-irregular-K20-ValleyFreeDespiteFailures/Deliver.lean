import experiments.fattree.runs.trial.Defs

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option crush.timeout 60
set_option trace.smt.classes true in
link_classes deliver_vc : deliverTable unfolding [Src, Iface, Orig, down, Bgp.noAdvertise, Bgp.noExport, Option.isSome_some,
  Option.isSome_none]

end FatTree.Irregular.K20.Trial
