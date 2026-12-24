import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# RF. Every edge router reaches the destination when links fail (12 pods, policy `irregular`)

The proof is a converges-before graph (`Proof.graph`, a `SystemCBGraph`) whose invariant is
`KeepsBlockP` with symbolic interfaces (`Proof.Iface`), whose link conditions are proved by the
SMT solver (`Proof.table_vc`, `Proof.origin_keeps`, `Proof.origin_delivers`), and whose
fault tolerance comes from 6 link-disjoint chains to every edge router
(`eventuallyStable_chains`, `Proof.chains_ok`). See `NOTES.md`.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network

set_option maxRecDepth 100000 in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine Proof.graph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty)
    Proof.targets 5 Proof.cert ?_ _ ?_ (bothWays network F) F hk ?_
  · intro f hf
    exact List.all_eq_true.mp Proof.chains_ok f hf
  · intro Y _ hQ i hi
    have hmem : (i, Proof.Idx.sel) ∈ Proof.targets := by
      simp only [Proof.targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true, exists_eq_right]
      simpa [IsEdge] using hi
    obtain ⟨b, hb, hbn, -⟩ := hQ _ hmem
    exact ⟨b, hb, hbn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF _ hij
    have hne : i ≠ j := by
      intro h
      subst h
      exact ((Proof.facts i).links l hl).2.2.2.2.1 hs
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [Theory.IndexedCBGraph.sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [Theory.IndexedCBGraph.sameLink]⟩

end FatTree.Irregular.K12
