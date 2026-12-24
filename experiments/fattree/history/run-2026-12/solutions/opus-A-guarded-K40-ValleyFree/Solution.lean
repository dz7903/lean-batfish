import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.K40Rest
import experiments.fattree.runs.trial.K40Block0
import experiments.fattree.runs.trial.K40Block1
import experiments.fattree.runs.trial.K40Block2
import experiments.fattree.runs.trial.K40Block3
import experiments.fattree.runs.trial.K40Block4
import experiments.fattree.runs.trial.K40Block5
import experiments.fattree.runs.trial.K40Block6
import experiments.fattree.runs.trial.K40Block7
import experiments.fattree.runs.trial.K40Block8
import experiments.fattree.runs.trial.K40Block9
import experiments.fattree.runs.trial.K40Block10
import experiments.fattree.runs.trial.K40Block11
import experiments.fattree.runs.trial.K40Block12
import experiments.fattree.runs.trial.K40Block13
import experiments.fattree.runs.trial.K40Block14
import experiments.fattree.runs.trial.K40Block15

/-!
# V. Every router reaches the destination along a valley-free path (40 pods, policy `guarded`)

The proof is generic (`FatTree.Sol.of_checks`, in `Proof.lean` and `Compute.lean`): it holds
of any network that passes computed checks, which `K40Rest` and `K40Block0`–`K40Block15`
establish by `native_decide` for this network. See `NOTES.md`.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  FatTree.Sol.of_checks Sol.rest fun k hk => match k, hk with
    | 0, _ => Sol.block_0 | 1, _ => Sol.block_1 | 2, _ => Sol.block_2 | 3, _ => Sol.block_3
    | 4, _ => Sol.block_4 | 5, _ => Sol.block_5 | 6, _ => Sol.block_6 | 7, _ => Sol.block_7
    | 8, _ => Sol.block_8 | 9, _ => Sol.block_9 | 10, _ => Sol.block_10 | 11, _ => Sol.block_11
    | 12, _ => Sol.block_12 | 13, _ => Sol.block_13 | 14, _ => Sol.block_14 | 15, _ => Sol.block_15
    | k + 16, h => absurd h (by omega)

end FatTree.Guarded.K40
