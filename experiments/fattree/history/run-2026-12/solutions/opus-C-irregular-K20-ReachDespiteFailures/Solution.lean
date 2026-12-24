import Crush.Frontend.Tactic
import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Chains

/-!
# RF. Every edge router reaches the destination when links fail (20 pods, policy `irregular`)

The proof: the converges-before graph `Sol.graph` (`Graph.lean`), whose invariant keeps every
router within a symbolic interface (`Defs.lean`, conditions proved by the SMT solver in
`Vcs.lean`), and ten link-disjoint chains to every edge router (`Chains.lean`), so that the
requirement is eventually stable when any nine links fail (`eventuallyStable_chains`).
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Sol

set_option maxRecDepth 100000
attribute [local irreducible] network snapshot

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (fun _ => keepsBlockP_empty) targets 9 cert ?_ _ ?_
    (bothWays network F) F hk ?_
  · intro f hf
    exact List.all_eq_true.mp chains_ok f hf
  · intro Y _ hQ i hi
    have hrole := edge_role i hi
    have hmem : (i, Pred.sel) ∈ targets := by
      unfold targets
      refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
      rcases hrole with h | h <;> simp [h]
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
    obtain ⟨-, hne, -⟩ := link_parts hl
    have hij' : i ≠ j := fun h => hne (by rw [hlj, h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    refine ⟨?_, (i, j), hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hij'
      · exact Ne.symm hij'
    · rcases hx with rfl | rfl <;> simp [sameLink]

end FatTree.Irregular.K20
