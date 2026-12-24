import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Vcs
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (20 pods, policy `irregular`)

By a converges-before graph (`Graph.lean`) whose invariant is `KeepsBlockP` with symbolic
interfaces (`Defs.lean`), and whose link conditions are proved by the SMT solver
(`Vcs.lean`, `link_classes`). See `NOTES.md`.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Sol.reach_of Sol.table_vc

end FatTree.Irregular.K20
