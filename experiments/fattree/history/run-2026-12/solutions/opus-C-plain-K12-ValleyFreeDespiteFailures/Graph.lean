import experiments.fattree.runs.trial.CB
import experiments.fattree.runs.trial.Valley

/-!
# The CB-graph of the network, and the chains of its targets
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Plain.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open IndexedCBGraph

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      isStep (kind l.sender, kind v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .conv, dst := v, own := [.base], concl := .conv } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  refine ⟨v, l, Array.mem_toList_iff.mp hl, ?_⟩
  split at he
  · rename_i h
    split at he
    · rename_i hs
      exact ⟨h, hs, (Option.some.inj he).symm⟩
    · cases he
  · cases he

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv v X := KeepsBlockP block (P v) X
  Q v i X := Q v i X
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edges he
    intro hc
    exact (link_facts v l hl).2.2.2.2 (congrArg Fin.val hc)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact base_root v Y x hx
    · exact e0_root Y x hx hY (hown .base (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hs, rfl⟩ := mem_edges he
    exact edge_vc v ⟨l.sender, h⟩ l hl rfl hs Y x hx hY hsrc (hown .base (by simp))

/-- The targets: the edge routers' selections. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun v => decide (FatTree.tier (hostOf network v) = some 0)).map (·, Idx.conv)

/-- Six link-disjoint chains to each target, found by search (not trusted). -/
def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 6 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 5 f.1 f.2 (cert f) = true := by
  native_decide

theorem edge_kinds0 : ∀ i : Fin network.size, FatTree.tier (hostOf network i) = some 0 →
    kind i = .e0 ∨ kind i = .e0x ∨ kind i = .ep := by
  native_decide

theorem edge_kinds (i : Fin network.size) (h : IsEdge network i) :
    kind i = .e0 ∨ kind i = .e0x ∨ kind i = .ep := edge_kinds0 i h

end FatTree.Plain.K12.Sol
