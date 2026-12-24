import experiments.fattree.runs.trial.CB

/-!
# The CB-graph of the network, and its connectivity
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP
open IndexedCBGraph

attribute [local irreducible] FatTree.Guarded.K40.network FatTree.Guarded.K40.snapshot

/-- The CB-graph, with its verification conditions on the system's update. -/
def G : SystemCBGraph network.system (FatTree.Quiet network) Ix ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he h
    obtain ⟨_, _, _, hne, _⟩ := mem_edges he
    exact hne (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    have hx' : x = #[] := hx
    subst hx'
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact conn_update v Y hY
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact mainc_update Y hY
      · exact sel_root Y hY (hown .mainc (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    have hx' : x = #[] := hx
    subst hx'
    obtain ⟨l, hl, hls, hne, hdel, hprem, hownl, hconcl⟩ := mem_edges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact edge_upd he Y hY hsrc (hown .conn (by rw [hownl]; simp))

/-- The predicates the requirement needs: every router selects the destination. -/
def targets : List (Fin network.size × Ix) := (List.finRange network.size).map (·, .sel)

/-- One chain of CB-edges from a CB-root to each target, found by `findChains` and checked. -/
def chainsCheck : Bool :=
  targets.all fun f => chainsOk roots edges 0 f.1 f.2 (findChains roots edges 1 f.1 f.2)

set_option maxRecDepth 100000 in
theorem chainsCheck_true : chainsCheck = true := by native_decide

theorem G_roots : G.roots = roots := by unfold G; rfl
theorem G_edges : G.edges = edges := by unfold G; rfl

theorem hconn : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 := by
  intro f hf
  have h := chainsCheck_true
  rw [chainsCheck.eq_1, List.all_eq_true] at h
  have := connected_of_chainsOk (F := []) (h f hf) [] (by simp) (by simp)
  rw [G_roots, G_edges]
  simpa using this

end FatTree.Guarded.K40.Sol
