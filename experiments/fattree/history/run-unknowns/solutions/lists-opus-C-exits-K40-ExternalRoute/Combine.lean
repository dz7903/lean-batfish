import experiments.fattree.runs.trial.Vc11
import experiments.fattree.runs.trial.Vc45
import experiments.fattree.runs.trial.Vc13
import experiments.fattree.runs.trial.Vc3
import experiments.fattree.runs.trial.Vc2
import experiments.fattree.runs.trial.Vc1
import experiments.fattree.runs.trial.Vc7
import experiments.fattree.runs.trial.X2
import experiments.fattree.runs.trial.Final

/-! The links' conditions, from the 46 modules of `link_classes`. -/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

attribute [local irreducible] network snapshot allLinks allLinks2

theorem table_links : table.links = allLinks := rfl

theorem vc_congr {L1 L2 : List (LinkSpec Lbl)} {l : LinkSpec Lbl} (h : (tableOf L1).Vc l) :
    (tableOf L2).Vc l := h

theorem tableOk : TableOk := by
  intro l hl h12 h13
  rw [table_links] at hl
  have hlt := l.label.cat_lt
  have mem : ∀ k, l.label.cat = k → l ∈ allLinks.filter (·.label.cat == k) :=
    fun k hk => List.mem_filter.mpr ⟨hl, by simp [hk]⟩
  match h : l.label.cat, hlt with
  | 0, _ => exact vc_congr (L2 := allLinks) (vc0 l (mem 0 h))
  | 1, _ => exact vc_congr (L2 := allLinks) (vc1 l (mem 1 h))
  | 2, _ => exact vc_congr (L2 := allLinks) (vc2 l (mem 2 h))
  | 3, _ => exact vc_congr (L2 := allLinks) (vc3 l (mem 3 h))
  | 4, _ => exact vc_congr (L2 := allLinks) (vc4 l (mem 4 h))
  | 5, _ => exact vc_congr (L2 := allLinks) (vc5 l (mem 5 h))
  | 6, _ => exact vc_congr (L2 := allLinks) (vc6 l (mem 6 h))
  | 7, _ => exact vc_congr (L2 := allLinks) (vc7 l (mem 7 h))
  | 8, _ => exact vc_congr (L2 := allLinks) (vc8 l (mem 8 h))
  | 9, _ => exact vc_congr (L2 := allLinks) (vc9 l (mem 9 h))
  | 10, _ => exact vc_congr (L2 := allLinks) (vc10 l (mem 10 h))
  | 11, _ => exact vc_congr (L2 := allLinks) (vc11 l (mem 11 h))
  | 12, _ => exact absurd h h12
  | 13, _ => exact absurd h h13
  | 14, _ => exact vc_congr (L2 := allLinks) (vc14 l (mem 14 h))
  | 15, _ => exact vc_congr (L2 := allLinks) (vc15 l (mem 15 h))
  | 16, _ => exact vc_congr (L2 := allLinks) (vc16 l (mem 16 h))
  | 17, _ => exact vc_congr (L2 := allLinks) (vc17 l (mem 17 h))
  | 18, _ => exact vc_congr (L2 := allLinks) (vc18 l (mem 18 h))
  | 19, _ => exact vc_congr (L2 := allLinks) (vc19 l (mem 19 h))
  | 20, _ => exact vc_congr (L2 := allLinks) (vc20 l (mem 20 h))
  | 21, _ => exact vc_congr (L2 := allLinks) (vc21 l (mem 21 h))
  | 22, _ => exact vc_congr (L2 := allLinks) (vc22 l (mem 22 h))
  | 23, _ => exact vc_congr (L2 := allLinks) (vc23 l (mem 23 h))
  | 24, _ => exact vc_congr (L2 := allLinks) (vc24 l (mem 24 h))
  | 25, _ => exact vc_congr (L2 := allLinks) (vc25 l (mem 25 h))
  | 26, _ => exact vc_congr (L2 := allLinks) (vc26 l (mem 26 h))
  | 27, _ => exact vc_congr (L2 := allLinks) (vc27 l (mem 27 h))
  | 28, _ => exact vc_congr (L2 := allLinks) (vc28 l (mem 28 h))
  | 29, _ => exact vc_congr (L2 := allLinks) (vc29 l (mem 29 h))
  | 30, _ => exact vc_congr (L2 := allLinks) (vc30 l (mem 30 h))
  | 31, _ => exact vc_congr (L2 := allLinks) (vc31 l (mem 31 h))
  | 32, _ => exact vc_congr (L2 := allLinks) (vc32 l (mem 32 h))
  | 33, _ => exact vc_congr (L2 := allLinks) (vc33 l (mem 33 h))
  | 34, _ => exact vc_congr (L2 := allLinks) (vc34 l (mem 34 h))
  | 35, _ => exact vc_congr (L2 := allLinks) (vc35 l (mem 35 h))
  | 36, _ => exact vc_congr (L2 := allLinks) (vc36 l (mem 36 h))
  | 37, _ => exact vc_congr (L2 := allLinks) (vc37 l (mem 37 h))
  | 38, _ => exact vc_congr (L2 := allLinks) (vc38 l (mem 38 h))
  | 39, _ => exact vc_congr (L2 := allLinks) (vc39 l (mem 39 h))
  | 40, _ => exact vc_congr (L2 := allLinks) (vc40 l (mem 40 h))
  | 41, _ => exact vc_congr (L2 := allLinks) (vc41 l (mem 41 h))
  | 42, _ => exact vc_congr (L2 := allLinks) (vc42 l (mem 42 h))
  | 43, _ => exact vc_congr (L2 := allLinks) (vc43 l (mem 43 h))
  | 44, _ => exact vc_congr (L2 := allLinks) (vc44 l (mem 44 h))
  | 45, _ => exact vc_congr (L2 := allLinks) (vc45 l (mem 45 h))
  | n + 46, hlt => omega

theorem table2_links : table2.links = allLinks2 := rfl

theorem vc2_congr {L1 L2 : List (LinkSpec Lbl2)} {l : LinkSpec Lbl2} (h : (table2Of L1).Vc l) :
    (table2Of L2).Vc l := h

theorem tableOk2 : TableOk2 := by
  intro l hl
  rw [table2_links] at hl
  have hlt : l.label.cat < 4 := by
    cases l.label with
    | keepX c => cases c <;> decide
    | delivX c B k => cases c <;> simp [Lbl2.cat]
  have mem : ∀ k, l.label.cat = k → l ∈ allLinks2.filter (·.label.cat == k) :=
    fun k hk => List.mem_filter.mpr ⟨hl, by simp [hk]⟩
  match h : l.label.cat, hlt with
  | 0, _ => exact vc2_congr (L2 := allLinks2) (vcx0 l (mem 0 h))
  | 1, _ => exact vc2_congr (L2 := allLinks2) (vcx1 l (mem 1 h))
  | 2, _ => exact vc2_congr (L2 := allLinks2) (vcx2 l (mem 2 h))
  | 3, _ => exact vc2_congr (L2 := allLinks2) (vcx3 l (mem 3 h))
  | n + 4, hlt => omega

end FatTree.Exits.K40.Sol
