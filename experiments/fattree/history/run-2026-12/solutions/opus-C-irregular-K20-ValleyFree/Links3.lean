import experiments.fattree.runs.trial.Tables

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

set_option maxHeartbeats 0 in
set_option crush.timeout 30 in
link_classes deliver_vc : deliverTable unfolding [InB, NR, IfaceB, Sendable, down, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Irregular.K20.Proof
