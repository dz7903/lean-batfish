import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 4 pods, policy `irregular`

Every edge router selects a route for the destination, and every selected route is valley-free,
whichever link fails. By the CB-graph of `Graph.lean` (`SystemCBGraph.eventuallyStable_chains`):

* the invariant (`Inv`, `KeepsBlockP` with the symbolic interfaces `P` of `Interfaces.lean`)
  holds at every time, and every route of the interfaces is valley-free (`valleyFree_of_B`);
* the predicates `Q v 0` of the edge routers each end two link-disjoint chains of CB-edges
  (`chains_ok`), so one failed link leaves each connected, and `Q v 0` gives a selected route.

The links' verification conditions are proved by the SMT solver (`Links.lean`, `Origin.lean`).
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph VF

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (fun _ => keepsBlockP_empty) targets 1 cert chains_ok _
    ?_ (bothWays network F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have h12 := edge_ge i hi
      have hmem : (i, 0) ∈ targets := by
        simp only [targets, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [h12]⟩
      obtain ⟨y, hy, hyn, -⟩ := hQ _ hmem
      exact ⟨y, hy, hyn⟩
    · have hP : P i.val r := (Every.ofKeepsP (hY i)).2.2.1 r hr.1 (by simp [InBlock, blk, hr.2])
      exact valleyFree_of_B hP.2
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨bl, hbl, hs⟩ := hF l hl
    have hne : l.1 ≠ l.2 := by
      intro h
      exact (link_facts hbl).2.2.2.2 (by rw [hs, h])
    rcases hxl with rfl | rfl
    · exact ⟨hne, l, hl, by simp [sameLink]⟩
    · exact ⟨fun h => hne h.symm, l, hl, by simp [sameLink]⟩

end FatTree.Irregular.K4
