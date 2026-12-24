import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.VF

/-!
# V. Every router reaches the destination along a valley-free path, whatever comes from outside (4 pods, policy `open`)

The CB-graph (`Graph.lean`) on the invariant `KeepsBlockP` with the symbolic interfaces of
`Defs.lean`: every router eventually and forever selects a route for the destination
(`Qb`), and every route it selects is in its interface, hence valley-free (`VF.lean`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem cbEdges_ne_chk : cbEdges.all (fun e => decide (fin e.1 ≠ fin e.2)) = true := by
  native_decide

/-- The CB-graph of the network. -/
def G : SystemCBGraph network.system (FatTree.Open network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := (List.finRange network.size).map (fun v => { router := v, concl := Idx.conn }) ++
    [{ router := fin 12, own := [Idx.conn], concl := Idx.best }]
  edges := cbEdges.map fun e =>
    { src := fin e.1, prem := Idx.best, dst := fin e.2, own := [Idx.conn], concl := Idx.best }
  edge_ne := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    have hc := List.all_eq_true.mp cbEdges_ne_chk _ huv
    simpa using hc
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x _ hY => inv_update v Y x hY
  root_update := by
    intro r hr Y x hx hY hown
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update v Y x hx
    · exact best_root Y x hx hY (hown Idx.conn (by simp))
  edge_update := by
    intro e he Y x hx hY hQ hown
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    have hc := List.all_eq_true.mp cbEdges_chk _ huv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact best_edge (fin u) (fin v) (by rw [fin_val hc.1.1.1.1, fin_val hc.1.1.1.2]; exact huv)
      Y x hx hY hQ (hown Idx.conn (by simp))

/-- Every router's `best` is connected. -/
theorem connected_chk : (List.finRange network.size).all (fun v =>
    connected G.roots G.edges v Idx.best) = true := by native_decide

end FatTree.Open.K4.Sol

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Open.K4.Sol

theorem valley_free :
    network.system.EventuallyStable (Open network) network.init
      (ValleyFree.Requirement network) := by
  refine G.eventuallyStable (X := network.init) (fun _ => keepsBlockP_empty)
    ((List.finRange network.size).map fun v => (v, Idx.best)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    exact IndexedCBGraph.Connected.of_connected
      (List.all_eq_true.mp connected_chk v (List.mem_finRange v))
  · intro Y hY hQ i
    obtain ⟨r, hr, hrn, -⟩ := hQ (i, Idx.best) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    exact vf_of_P i r' ((Every.ofKeepsP (hY i)).2.2.1 r' hr'.1 (inBlock_iff.mpr hr'.2))

end FatTree.Open.K4
