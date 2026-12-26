import experiments.fattree.runs.trial.VcDeliver0
import experiments.fattree.runs.trial.VcDeliver1
import experiments.fattree.runs.trial.VcDeliver2
import experiments.fattree.runs.trial.VcDeliver3
import experiments.fattree.runs.trial.VcDeliver4
import experiments.fattree.runs.trial.VcDeliver5
import experiments.fattree.runs.trial.VcDeliver6
import experiments.fattree.runs.trial.VcDeliver7

/-! # The delivery conditions, gathered -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Staged

theorem mem_table_links {L : List (LinkSpec Lbl)} {l : LinkSpec Lbl} : l ∈ (table L).links ↔ l ∈ L :=
  Iff.rfl

theorem vc_congr {L1 L2 : List (LinkSpec Lbl)} (l : LinkSpec Lbl) : (table L1).Vc l ↔ (table L2).Vc l :=
  Iff.rfl

theorem deliver_all : ∀ l ∈ (table deliverLinks).links, (table deliverLinks).Vc l := by
  intro l hl
  rw [mem_table_links] at hl
  have hk : l.receiver % 8 < 8 := Nat.mod_lt _ (by decide)
  have hmem : ∀ k, l.receiver % 8 = k → l ∈ (deliverLinks.filter fun l => l.receiver % 8 == k) :=
    fun k hk => List.mem_filter.mpr ⟨hl, by simp [hk]⟩
  match h : l.receiver % 8, hk with
  | 0, _ => exact (vc_congr l).mp (deliver0Ok l (mem_table_links.mpr (hmem 0 h)))
  | 1, _ => exact (vc_congr l).mp (deliver1Ok l (mem_table_links.mpr (hmem 1 h)))
  | 2, _ => exact (vc_congr l).mp (deliver2Ok l (mem_table_links.mpr (hmem 2 h)))
  | 3, _ => exact (vc_congr l).mp (deliver3Ok l (mem_table_links.mpr (hmem 3 h)))
  | 4, _ => exact (vc_congr l).mp (deliver4Ok l (mem_table_links.mpr (hmem 4 h)))
  | 5, _ => exact (vc_congr l).mp (deliver5Ok l (mem_table_links.mpr (hmem 5 h)))
  | 6, _ => exact (vc_congr l).mp (deliver6Ok l (mem_table_links.mpr (hmem 6 h)))
  | 7, _ => exact (vc_congr l).mp (deliver7Ok l (mem_table_links.mpr (hmem 7 h)))

end FatTree.Exits.K40.Trial
