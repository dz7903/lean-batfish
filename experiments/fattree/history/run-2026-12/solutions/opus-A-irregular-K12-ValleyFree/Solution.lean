import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Main

/-!
# V. Every router reaches the destination along a valley-free path (12 pods, policy `irregular`)

The proof is in `experiments.fattree.runs.trial.Main`; see `NOTES.md`.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Trial.main

end FatTree.Irregular.K12
