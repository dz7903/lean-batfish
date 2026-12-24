import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.K40Links
import experiments.fattree.runs.trial.K40Checks
import experiments.fattree.runs.trial.K40Origin

/-!
# V. Edge routers reach the destination along valley-free paths (40 pods, policy `plain`)

The proof is a converges-before graph (`FatTree.PlainVF.graph`, `Graph.lean`) with symbolic
interfaces (`Defs.lean`) whose link conditions the SMT solver proves (`K40Links.lean`).
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  FatTree.PlainVF.eventuallyStable_edgeValleyFree netCheck_ok links_vc originVC e0Check_ok
    parentCheck_ok tierFacts

end FatTree.Plain.K40
