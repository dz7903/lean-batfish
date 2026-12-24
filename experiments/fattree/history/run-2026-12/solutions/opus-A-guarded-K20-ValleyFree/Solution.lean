import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path (20 pods, policy `guarded`)

The proof is `Sol.valley_free_of_checks` (`Proof.lean`): any network that passes the checks
`Sol.allChecks` (`Defs.lean`) has the property. The checks on this network are computed.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.valley_free_of_checks (U := Sol.UA) (o := Sol.e00) (d := Sol.dist) (f := Sol.feed)
    (by native_decide)

end FatTree.Guarded.K20
