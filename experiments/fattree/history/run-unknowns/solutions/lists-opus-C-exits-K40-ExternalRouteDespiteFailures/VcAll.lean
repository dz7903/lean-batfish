import experiments.fattree.runs.trial.VcUp0
import experiments.fattree.runs.trial.VcUp1
import experiments.fattree.runs.trial.VcUp2
import experiments.fattree.runs.trial.VcUp3
import experiments.fattree.runs.trial.VcUp4
import experiments.fattree.runs.trial.VcUp5
import experiments.fattree.runs.trial.VcUp6
import experiments.fattree.runs.trial.VcUp7
import experiments.fattree.runs.trial.VcKeep1
import experiments.fattree.runs.trial.VcKeep2
import experiments.fattree.runs.trial.VcKeep3
import experiments.fattree.runs.trial.VcKeep4
import experiments.fattree.runs.trial.VcKeep5
import experiments.fattree.runs.trial.VcKeep6
import experiments.fattree.runs.trial.VcKeep7
import experiments.fattree.runs.trial.VcKeep8

/-! # The link conditions of the invariant, gathered -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

theorem mem_table_links' {L : List (LinkSpec Lbl)} {l : LinkSpec Lbl} : l ∈ (table L).links ↔ l ∈ L :=
  Iff.rfl

theorem vc_congr' {L1 L2 : List (LinkSpec Lbl)} (l : LinkSpec Lbl) : (table L1).Vc l ↔ (table L2).Vc l :=
  Iff.rfl

theorem keep_all : ∀ t b, 1 ≤ t → t ≤ 8 →
    ∀ l ∈ (table (keepLinks t b)).links, (table (keepLinks t b)).Vc l := by
  intro t b h1 h8
  match t, b, h1, h8 with
  | 1, true, _, _ => exact keep1T | 1, false, _, _ => exact keep1F
  | 2, true, _, _ => exact keep2T | 2, false, _, _ => exact keep2F
  | 3, true, _, _ => exact keep3T | 3, false, _, _ => exact keep3F
  | 4, true, _, _ => exact keep4T | 4, false, _, _ => exact keep4F
  | 5, true, _, _ => exact keep5T | 5, false, _, _ => exact keep5F
  | 6, true, _, _ => exact keep6T | 6, false, _, _ => exact keep6F
  | 7, true, _, _ => exact keep7T | 7, false, _, _ => exact keep7F
  | 8, true, _, _ => exact keep8T | 8, false, _, _ => exact keep8F

theorem up_all : ∀ l ∈ (table upSpecs).links, (table upSpecs).Vc l := by
  intro l hl
  rw [mem_table_links'] at hl
  have hk : l.receiver % 8 < 8 := Nat.mod_lt _ (by decide)
  have hmem : ∀ k, l.receiver % 8 = k → l ∈ (upSpecs.filter fun l => l.receiver % 8 == k) :=
    fun k hk => List.mem_filter.mpr ⟨hl, by simp [hk]⟩
  match h : l.receiver % 8, hk with
  | 0, _ => exact (vc_congr' l).mp (up0Ok l (mem_table_links'.mpr (hmem 0 h)))
  | 1, _ => exact (vc_congr' l).mp (up1Ok l (mem_table_links'.mpr (hmem 1 h)))
  | 2, _ => exact (vc_congr' l).mp (up2Ok l (mem_table_links'.mpr (hmem 2 h)))
  | 3, _ => exact (vc_congr' l).mp (up3Ok l (mem_table_links'.mpr (hmem 3 h)))
  | 4, _ => exact (vc_congr' l).mp (up4Ok l (mem_table_links'.mpr (hmem 4 h)))
  | 5, _ => exact (vc_congr' l).mp (up5Ok l (mem_table_links'.mpr (hmem 5 h)))
  | 6, _ => exact (vc_congr' l).mp (up6Ok l (mem_table_links'.mpr (hmem 6 h)))
  | 7, _ => exact (vc_congr' l).mp (up7Ok l (mem_table_links'.mpr (hmem 7 h)))

end FatTree.Exits.K40.Trial
