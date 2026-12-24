import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.K40Base

/-!
# The verification conditions of the BGP links of the fat tree with 40 pods

`link_classes` proves the conditions of the 64000 BGP sessions (and the main-RIB exports of
`edge0_0`) from one condition per class of links, each proved by the SMT solver.
-/

set_option maxRecDepth 100000

namespace FatTree.Guarded.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree.GuardedProof

/-- The link table of the network. -/
def tbl : LinkTable Label := linkTable network

set_option maxHeartbeats 0 in
link_classes tbl_vc : tbl unfolding [linkTable, specOf, LPre, LPost, LErr, Iface, IfaceA, deliv,
  down, Clean, Bgp.noAdvertise, Bgp.noExport]

end FatTree.Guarded.K40.Proof
