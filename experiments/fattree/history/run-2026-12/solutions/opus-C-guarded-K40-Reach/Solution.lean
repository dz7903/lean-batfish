import experiments.fattree.runs.trial.K40Links
import experiments.fattree.runs.trial.K40Orig
import experiments.fattree.runs.trial.K40Checks

/-!
# R. Every router reaches the destination (40 pods, policy `guarded`)

The property follows from the CB-graph `FatTree.GuardedProof.graph` by
`SystemCBGraph.eventuallyStable` (`FatTree.GuardedProof.reach_of`), with

* the verification conditions of the links, proved by the SMT solver (`K40Links`);
* those of `edge0_0`'s redistribution, proved by the SMT solver (`K40Orig`);
* the checks of the topology and of configuration literals, and the chain certificates of the
  CB-graph's connectivity (`K40Checks`).
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  FatTree.GuardedProof.reach_of (k := Proof.k0) Proof.checks Proof.tbl_vc Proof.e00_keeps
    Proof.e00_some Proof.chains

end FatTree.Guarded.K40
