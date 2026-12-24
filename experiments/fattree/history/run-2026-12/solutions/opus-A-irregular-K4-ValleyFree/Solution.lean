import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Main

/-!
# V. Every router reaches the destination along a valley-free path (4 pods, policy `irregular`)

The proof is in `Main.lean`; see `NOTES.md`.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Sol.main

end FatTree.Irregular.K4
