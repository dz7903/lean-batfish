import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main

/-!
# R. Every router reaches the destination (4 pods, policy `plain`)

The proof is in `Main.lean` (`FatTreeTrial.main`); see `NOTES.md`.
-/

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  FatTreeTrial.main

end FatTree.Plain.K4
