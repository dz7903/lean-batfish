import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Proofs
import experiments.fattree.runs.trial.VcsInv
import experiments.fattree.runs.trial.VcsDel

/-!
# RF for the fat tree with 12 pods, policy `plain`, by a converges-before graph

See `NOTES.md`.
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Plain.K12.Sol

/-- The CB-graph of the network. -/
def cbGraph : SystemCBGraph network.system (Quiet network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Qp
  roots := cbRoots
  edges := cbEdges
  edge_ne e he := by
    simp only [cbEdges, List.mem_flatMap] at he
    obtain ⟨v, -, he⟩ := he
    simp only [edgesTo, List.mem_filterMap] at he
    obtain ⟨l, hl, he⟩ := he
    split at he
    · split at he
      · rename_i h hd
        cases he
        simp only [mkEdge, ne_eq]
        intro heq
        rw [← heq] at hd
        simp at hd
      · cases he
    · cases he
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update invOk v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [cbRoots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update v Y x hx hY
    · exact origin_update invOk Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := edge_update invOk delOk e he Y x hx hY hsrc hown

set_option maxRecDepth 100000 in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine cbGraph.eventuallyStable_chains (fun _ => keepsBlockP_empty) targets 5 cert chains_ok _
    ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Pred.lvl (dist i.val)) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by simpa [isEdgeB, IsEdge] using hi, rfl⟩
    obtain ⟨-, y, hy, hyd, -⟩ := hQ _ hmem
    exact ⟨y, hy, hyd⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hl : Link network i j := hF (i, j) hij
    have hne : i ≠ j := link_ne hl
    rcases hx with hx | hx <;> subst hx
    · refine ⟨hne, (i, j), hij, ?_⟩
      unfold IndexedCBGraph.sameLink
      exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
    · refine ⟨Ne.symm hne, (i, j), hij, ?_⟩
      unfold IndexedCBGraph.sameLink
      exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true rfl))

end FatTree.Plain.K12
