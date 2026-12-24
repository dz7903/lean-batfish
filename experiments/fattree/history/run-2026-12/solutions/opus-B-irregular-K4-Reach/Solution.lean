import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (4 pods, policy `irregular`)

By the CB-graph `FatTree.Irregular.K4.Proof.graph` (`Graph.lean`): every router's predicate
`Has` (it selects a route for the destination) is connected to the CB-roots, so it holds from
some time on (`SystemCBGraph.eventuallyStable`).
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  Proof.graph.eventuallyStable (X := network.init)
    (fun _ => ⟨keepsBlock_empty, keepsBlock_empty⟩)
    ((List.finRange Proof.n).map fun v => (v, 1)) Proof.has_connected _
    fun Y _ hQ i => by
      have h := hQ (i, 1) (by simp)
      simp only [Proof.graph, Proof.Q, Nat.one_ne_zero, ↓reduceIte] at h
      obtain ⟨r, hr, hrn, _⟩ := h
      exact ⟨r, hr, hrn⟩

end FatTree.Irregular.K4
