import experiments.fattree.runs.trial.ChecksG
import experiments.fattree.runs.trial.ChecksA
import experiments.fattree.runs.trial.ChecksB
import experiments.fattree.runs.trial.ChecksC
import experiments.fattree.runs.trial.ChecksD
import experiments.fattree.runs.trial.ChecksV

/-! The computed facts, checked by evaluation (split in modules so that they build in parallel). -/

namespace FatTree.Plain.K4.Sol

theorem chk {i : Nat} (hi : i < 20) : chkRouter i = true := by
  have hA := hAllA
  have hB := hAllB
  have hC := hAllC
  have hD := hAllD
  simp only [List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hA hB hC hD
  by_cases h1 : i < 5
  · simpa using hA i h1
  by_cases h2 : i < 10
  · simpa [Nat.sub_add_cancel (by omega : 5 ≤ i)] using hB (i - 5) (by omega)
  by_cases h3 : i < 15
  · simpa [Nat.sub_add_cancel (by omega : 10 ≤ i)] using hC (i - 10) (by omega)
  · simpa [Nat.sub_add_cancel (by omega : 15 ≤ i)] using hD (i - 15) (by omega)

end FatTree.Plain.K4.Sol
