import experiments.fattree.runs.trial.Spec

/-! # No condition is of class 0: every link's case is one of the 8 classes -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

theorem part0_empty : part0.links.isEmpty = true := by native_decide

theorem part0_ok : ∀ l ∈ part0.links, part0.Vc l := by
  intro l hl
  have h := part0_empty
  rw [List.isEmpty_iff] at h
  rw [h] at hl
  cases hl

end FatTree.Paths.K4.Trial
