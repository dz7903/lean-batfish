import experiments.fattree.runs.trial.Links0
import experiments.fattree.runs.trial.Links1
import experiments.fattree.runs.trial.Links2
import experiments.fattree.runs.trial.Links3
import experiments.fattree.runs.trial.Links4
import experiments.fattree.runs.trial.Links5
import experiments.fattree.runs.trial.Links6
import experiments.fattree.runs.trial.Links7
import experiments.fattree.runs.trial.Links8

/-! # The conditions of every link and import, from those of each class of AS paths -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem table_ok : ∀ l ∈ table.links, table.Vc l := by
  refine LinkTable.vc_of_parts (n := 9) caseOf (fun j hj => ?_) (by decide)
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok
  · exact part1_ok
  · exact part2_ok
  · exact part3_ok
  · exact part4_ok
  · exact part5_ok
  · exact part6_ok
  · exact part7_ok
  · exact part8_ok

end FatTree.Paths.K4.Trial
