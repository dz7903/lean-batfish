import experiments.fattree.runs.trial.Links

/-! # The verification conditions of all the links, from the two tables of `Links` -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

attribute [local irreducible] network

theorem vc_of_A {l : LinkSpec Lbl} (h : tableA.Vc l) : table.Vc l := by
  unfold LinkTable.Vc at h ⊢; exact h

theorem vc_of_B {l : LinkSpec Lbl} (h : tableB.Vc l) : table.Vc l := by
  unfold LinkTable.Vc at h ⊢; exact h

theorem links_vc : ∀ l ∈ table.links, table.Vc l := by
  intro l hl
  by_cases h : isHard l = true
  · exact vc_of_B (linksB_vc l (by unfold tableB; exact List.mem_filter.mpr ⟨hl, h⟩))
  · exact vc_of_A (linksA_vc l (by unfold tableA; exact List.mem_filter.mpr ⟨hl, by simpa using h⟩))

end FatTree.Guarded.K12.Trial
