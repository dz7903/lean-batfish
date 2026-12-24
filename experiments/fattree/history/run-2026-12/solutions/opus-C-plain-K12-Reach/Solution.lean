import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (12 pods, policy `plain`)

The proof is a converges-before graph (`Graph.lean`) whose invariant keeps, at every router,
the routes for the destination within an interface on their attributes (`Defs.lean`), with the
links' verification conditions proved by the SMT solver (`Links0.lean`, `Links1.lean`,
`Links2.lean`), see `NOTES.md`.
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Trial.reach_proof

end FatTree.Plain.K12
