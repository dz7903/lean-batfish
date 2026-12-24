import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# RF for the fat tree with 4 pods under the policy `open`

The proof is the CB-graph `Proof.graph` (`Graph.lean`): its invariant keeps every router's
routes for the destination within a symbolic interface (`Defs.lean`, link conditions by the
SMT solver in `Keep.lean`), its CB-edges carry a selected route over the links of `cbLinks`
(`Deliv.lean`, by the solver), and each edge router ends two link-disjoint chains, so one
failed link leaves one (`eventuallyStable_chains`).
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Proof

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty) targets 1
    cert cert_ok _ ?_ (bothWays network F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, Pd.sel) ∈ targets :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by
          simpa using edge_ge i hi⟩, rfl⟩
      obtain ⟨r, hr, hn, -⟩ := hQ _ hmem
      exact ⟨r, hr, hn⟩
    · exact P_origin (best_fits (hY i) hr.1 hr.2)
  · intro x hx
    obtain ⟨⟨i, j⟩, hl, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨bl, hbl, hs⟩ := hF _ hl
    have hne : j ≠ i := by
      intro h
      exact (struct i).links bl hbl |>.2.2.2.1 (by rw [hs, h])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, _, hl, by simp [sameLink]⟩
    · exact ⟨hne, _, hl, by simp [sameLink]⟩

end FatTree.Open.K4
