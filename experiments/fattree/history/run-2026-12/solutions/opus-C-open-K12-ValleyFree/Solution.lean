import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V for the fat tree with 12 pods, policy `open`

The proof is a converges-before graph (`Graph.lean`): a `SystemCBGraph` of the network whose
invariant keeps the routes of every router for the destination in a symbolic interface
(`Roles.lean`, `Inv.lean`), whose converged predicates say that every router selects a route
for the destination, and whose conditions on the links are proved by the SMT solver
(`KeepProof.lean`, `DelivProof.lean`, `Local.lean`). Eventual stability comes from
`SystemCBGraph.eventuallyStable`; valley-freeness from the interfaces (`Valley.lean`).
See `NOTES.md`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) :=
  Trial.valley_free_cb

end FatTree.Open.K12
