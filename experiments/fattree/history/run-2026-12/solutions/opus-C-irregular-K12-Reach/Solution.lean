import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.LinksE
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (12 pods, policy `irregular`)

The CB-graph of `Graph.lean` (`Sol.G`), with the conditions of every BGP link proved by
`link_classes` (`LinksE.lean`, `Links.lean`).
-/

attribute [local irreducible] FatTree.Irregular.K12.network FatTree.Irregular.K12.snapshot

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

/-- The condition of every link of the network. -/
theorem Sol.table_vc : ∀ l ∈ Sol.table.links, Sol.table.Vc l := by
  intro l hl
  by_cases h : l.label.src = .e00
  · exact Sol.tableE_vc l (List.mem_filter.mpr ⟨hl, by rw [h]; rfl⟩)
  · exact Sol.tableR_vc l (List.mem_filter.mpr ⟨hl, by simp only [bne_iff_ne, ne_eq]; exact h⟩)

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Sol.reach_of Sol.table_vc

end FatTree.Irregular.K12
