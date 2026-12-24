import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Proof

/-!
# R. Every router reaches the destination (12 pods, policy `guarded`)

Proved with a converges-before graph (`Proof.lean`, `SystemCBGraph.eventuallyStable`), whose
checks on the fat tree are computed (`Facts.lean`).
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of_facts allFacts_true

end FatTree.Guarded.K12
