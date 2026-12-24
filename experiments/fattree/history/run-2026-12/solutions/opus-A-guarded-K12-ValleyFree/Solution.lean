import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Assemble

/-!
# V for the fat tree with 12 pods, policy `guarded`

The proof (see `NOTES.md`): the routes each router may hold for the destination are among
lists `Proof.U` computed in `Data.lean`, all valley-free; and each router eventually selects
one, from the origin `edge0_0` outward. Both follow from checks on the network
(`Proof.allB`), computed here once.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem checks : Proof.allB network Proof.U = true := by native_decide

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Proof.valley_free_of network Proof.U checks

end FatTree.Guarded.K12
