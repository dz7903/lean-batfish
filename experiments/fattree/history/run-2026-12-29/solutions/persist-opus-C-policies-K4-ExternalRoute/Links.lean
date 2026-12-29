import experiments.fattree.runs.trial.Links0
import experiments.fattree.runs.trial.Links1
import experiments.fattree.runs.trial.Links2
import experiments.fattree.runs.trial.Links3

/-!
# The conditions of every link and every import, by the solver

`link_classes` over four parts of the table of the `ReachSpec` (`Spec.lean`), by the receiver's index
modulo 4, joined by `LinkTable.vc_of_parts`.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem table_ok : ∀ l ∈ table.links, table.Vc l := by
  refine LinkTable.vc_of_parts (n := 4) (fun l => l.receiver) (fun j hj => ?_) (by decide)
  match j, hj with
  | 0, _ => exact table0_ok
  | 1, _ => exact table1_ok
  | 2, _ => exact table2_ok
  | 3, _ => exact table3_ok
  | _ + 4, hj => exact absurd hj (by omega)

end Company.Policies.K4.Trial
