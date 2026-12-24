import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.CB

/-!
# R. Every router reaches the destination (4 pods, policy `irregular`)

By a converges-before graph (`Trial.G`, see `CB.lean`) whose invariant keeps each router's
routes for the destination within a symbolic interface (`Defs.lean`); the conditions of the
links are proved by the SMT solver with `link_classes` (`Links.lean`).
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

namespace Trial

open LeanBatfish.Theory IndexedCBGraph

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edges_ok
  inv_empty := inv_empty
  inv_update := inv_update
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact root_conn v Y x hx hY
    · exact root_sel Y x hx hY (hown .conn (by simp))
  edge_update := fun _ he Y x hx hY hsrc hown => edge_sel he Y x hx hY hsrc hown

end Trial

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Trial.G.eventuallyStable (fun v => Trial.inv_empty v)
    ((List.finRange network.size).map fun v => (v, Trial.Idx.sel)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact LeanBatfish.Theory.IndexedCBGraph.Connected.of_connected (Trial.connected_ok v)
  · intro Y _ hQ i
    obtain ⟨y, hy, hyn, _⟩ := hQ (i, .sel) (by simp)
    exact ⟨y, hy, hyn⟩

end FatTree.Irregular.K4
