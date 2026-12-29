import experiments.fattree.runs.trial.Part0
import experiments.fattree.runs.trial.Part1
import experiments.fattree.runs.trial.Part2
import experiments.fattree.runs.trial.Part3

/-! The conditions of all the links of the table, from its four parts. -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Staged

theorem ftable_ok : ∀ l ∈ ftable.links, ftable.Vc l :=
  LinkTable.vc_of_parts (n := 4) linkNum (fun j hj =>
    match j, hj with
    | 0, _ => table0_ok
    | 1, _ => table1_ok
    | 2, _ => table2_ok
    | 3, _ => table3_ok
    | _ + 4, h => absurd h (by omega)) (by decide)

end FatTree.Paths.K4.Trial
