import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Steps
import experiments.fattree.runs.trial.Origin

/-!
# R for the fat tree with 4 pods under `open`, by a converges-before graph

See `NOTES.md`. The invariant (`Inv`) keeps every router's routes for the destination within an
interface stated on the route's attributes (`Iface`), the CB-graph (`Graph.lean`) has a root
`conn` at every router and `sel` at `edge0_0`, and edges that carry `sel` along the valley-free
paths. Link conditions are proved by the SMT solver (`Links.lean`).
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph FatTree.Open.K4.Trial

/-- The CB-graph of the network. -/
def cbGraph : SystemCBGraph network.system (Open network) Bool {} where
  Inv := Inv
  Q := Q
  roots := Trial.roots
  edges := Trial.edges
  edge_ne := edges_ne
  inv_empty _ := keepsBlockP_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    rcases root_shape r hr with h | ⟨h12, hown0, hc⟩
    · rw [h]; exact conn_update r.router Y x hx hY
    · rw [hc]; exact sel_root r.router h12 Y x hx hY (hown false (by simp [hown0]))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hp, ho, hc⟩ := edge_shape e he
    rw [hc]
    rw [hp] at hsrc
    exact sel_edge e he Y x hx hY hsrc (hown false (by simp [ho]))

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) := by
  refine cbGraph.eventuallyStable (fun _ => keepsBlockP_empty)
    ((List.finRange n).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact Connected.of_connected (sel_connected v)
  · intro Y hY hQ i
    obtain ⟨r, hr, hrn, _⟩ := hQ (i, true) (by simp)
    refine ⟨⟨r, hr, hrn⟩, fun s ⟨hs, hsn⟩ => ?_⟩
    have hk := (Every.ofKeepsP (hY i)).2.2.1 s hs
    exact fromOrigin_of_iface _ s (hk (by simp [InBlock, blk, hsn]))

end FatTree.Open.K4
