import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.CB

/-!
# VF for the fat tree with 20 pods, policy `irregular`

The CB-graph `Trial.graph` (`CB.lean`) with link-disjoint chains to every edge router
(`Trial.chains_ok`): any 9 failed links miss one of its 10 chains, so every edge router keeps
selecting a route for the destination, and the invariant (`Inv.lean`, the interfaces of
`Defs.lean`) makes every selected route valley-free (`Bridge.lean`).
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine Trial.graph.eventuallyStable_chains (X := network.init) (fun v => Trial.inv_empty v)
    Trial.targets 9 Trial.cert ?_ _ Trial.requirement (bothWays network F) F hk ?_
  · intro f hf
    exact List.all_eq_true.mp Trial.chains_ok f hf
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
    have hne : j ≠ i := by
      intro h
      exact (Trial.link_spec ((Trial.rspec i).links l hl)).2.1 (by rw [hlj, h])
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [Theory.IndexedCBGraph.sameLink]⟩
    · exact ⟨hne, (i, j), hij, by simp [Theory.IndexedCBGraph.sameLink]⟩

end FatTree.Irregular.K20
