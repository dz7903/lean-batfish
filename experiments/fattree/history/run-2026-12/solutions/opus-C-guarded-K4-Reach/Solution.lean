import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Graph

/-!
# R. Every router reaches the destination (4 pods, policy `guarded`)

The CB-graph `Proof.G` (`Graph.lean`): its invariant keeps every router's routes for the
destination within a symbolic interface (`KeepsBlockP`, `Invariant.lean`), whose link conditions
the SMT solver proves (`Links.lean`); its converged predicates say that a router resolves its
neighbors' addresses and selects a route for the destination. Every router's `sel` predicate is
connected to the CB-roots, so the requirement is eventually stable (`eventuallyStable`).
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  refine Proof.G.eventuallyStable (fun _ => keepsBlockP_empty) Proof.targets
    (fun f hf => Theory.IndexedCBGraph.Connected.of_connected
      (List.all_eq_true.mp Proof.targets_connected f hf)) _ ?_
  intro Y _ hQ i
  obtain ⟨r, hr, hn, -⟩ := hQ (i, .sel) (by simp [Proof.targets])
  exact ⟨r, hr, hn⟩

end FatTree.Guarded.K4
