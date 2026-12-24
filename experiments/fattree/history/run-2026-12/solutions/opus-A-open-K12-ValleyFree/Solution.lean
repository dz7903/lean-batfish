import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Main

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (12 pods, policy `open`)

The proof is `FatTree.Trial.valley_free_of_checks`, for any network that passes the checks of
`experiments.fattree.runs.trial.Checks`; the fat tree passes them (`allB_true`,
`stepCheck_true`, by `native_decide`). See `NOTES.md`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) :=
  FatTree.Trial.valley_free_of_checks FatTree.Trial.allB_true FatTree.Trial.stepCheck_true

end FatTree.Open.K12
