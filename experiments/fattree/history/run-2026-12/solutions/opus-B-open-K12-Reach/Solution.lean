import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Assembly

/-!
# R. Every router reaches the destination, whatever comes from outside (12 pods, policy `open`)

The proof is a converges-before graph (`Proof.graph`, a `SystemCBGraph`), whose conclusion is
`SystemCBGraph.eventuallyStable` (`Proof.reach_of_checks`). Its invariant and predicates are
established for any network passing computed checks, and the fat tree passes them
(`Proof.allChecks_ok`, by `native_decide`).
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) :=
  Proof.reach_of_checks Proof.allChecks_ok

end FatTree.Open.K12
