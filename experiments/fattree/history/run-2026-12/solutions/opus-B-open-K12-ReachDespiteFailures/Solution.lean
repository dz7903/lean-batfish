import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# RF for the fat tree with 12 pods, policy `open`, by a converges-before graph

The CB-graph is `graph` (`Proof.lean`), instantiated with the data computed in `Data.lean`;
eventual stability when up to 5 links fail comes from `SystemCBGraph.eventuallyStable_chains`,
with 6 link-disjoint chains of the CB-graph to the `has` predicate of every edge router.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  have hcert : ∀ f ∈ targets, IndexedCBGraph.chainsOk (graph checks).roots (graph checks).edges 5
      f.1 f.2 (cert f) = true := by
    have hr : (graph checks).roots = roots := by simp only [graph, roots]
    have he : (graph checks).edges = edges := by simp only [graph, edges]
    rw [hr, he]
    have := chk_cert
    simp only [List.all_eq_true] at this
    exact this
  exact (graph checks).eventuallyStable_chains (X := network.init)
    (fun v => (graph checks).inv_empty v) targets 5 cert hcert _
    (fun Y hY hQ => requirement_of checks Y hY hQ) (bothWays network F) F hk
    (failed_links checks F hF)

end FatTree.Open.K12
