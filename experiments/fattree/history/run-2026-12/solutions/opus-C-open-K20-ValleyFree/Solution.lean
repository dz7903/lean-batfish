import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Final

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (20 pods, policy `open`)

The proof is `FatTree.Open.K20.Proof.valley_free` (`Final.lean`): a converges-before graph of
the network (`SystemCBGraph.eventuallyStable`), whose invariant keeps each router's routes for
the destination within a symbolic interface (`KeepsBlockP`), with the conditions of the BGP
sessions proved by the SMT solver (`link_classes`, `Links.lean`).
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) :=
  Proof.valley_free

end FatTree.Open.K20
