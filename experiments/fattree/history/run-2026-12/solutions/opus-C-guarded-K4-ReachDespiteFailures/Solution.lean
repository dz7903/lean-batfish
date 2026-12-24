import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF. Every edge router reaches the destination when links fail (4 pods, policy `guarded`)

The CB-graph `Proof.graph` (`Graph.lean`): its invariant keeps every router within a symbolic
interface (`Inv.lean`), its link conditions are proved by the SMT solver (`Links.lean`,
`Redist.lean`), and every edge router's predicate `best` ends two link-disjoint chains
(`cert_ok`), so one failed link leaves it connected (`eventuallyStable_chains`).
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Proof

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (fun _ => keepsBlockP_empty) targets 1 cert cert_ok _
    ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Idx.best) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true, exists_eq_right]
      simpa [IsEdge] using hi
    obtain ⟨b, hb, hbn, -⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF _ hij
    have hne : i ≠ j := fun h => (linkFacts i hl).2.1 (by rw [hs, h])
    refine ⟨?_, (i, j), hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact fun h => hne h.symm
    · rcases hx with rfl | rfl <;> simp [IndexedCBGraph.sameLink]

end FatTree.Guarded.K4
