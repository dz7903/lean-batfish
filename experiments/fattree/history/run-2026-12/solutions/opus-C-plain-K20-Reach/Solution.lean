import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.I20

/-!
# R. Every router reaches the destination (20 pods, policy `plain`)

The proof is a CB-graph of the network (`FatTree.PlainSol.graph`, a `SystemCBGraph`) whose
invariant keeps every router's routes for the destination within symbolic interfaces
(`KeepsBlockP` with `FatTree.PlainSol.P`), with the links' verification conditions proved by
the SMT solver (`link_classes`, `FatTree.PlainSol.V20.vcs`). See `NOTES.md`.
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  FatTree.PlainSol.V20.reach

end FatTree.Plain.K20
