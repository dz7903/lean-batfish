import experiments.fattree.runs.trial.Graph
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# RF for the fat tree with 12 pods under `plain`, by a converges-before graph

The CB-graph `FatTree.Sol.K12.graph` (`Graph.lean`) has, for every edge router, 6 pairwise
link-disjoint chains from the CB-roots at `edge0_0` (found by `findChains`, checked by
`chainsOk`), so its `route` predicate stays connected when any 5 links fail
(`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTree.Sol.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Plain.K12 FatTree.Sol

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The edge routers. -/
def isEdgeB (i : Fin n) : Bool := tier (hostOf network i) == some 0

/-- The predicates the property needs: `route` at every edge router. -/
def targets : List (Fin n × Pred) := ((List.finRange n).filter isEdgeB).map (·, .route)

/-- The disjoint chains, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin n × Pred) : List Chain := findChains roots edges 6 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk graph.roots graph.edges 5 f.1 f.2 (cert f) = true := by
  have h : targets.all (fun f => chainsOk graph.roots graph.edges 5 f.1 f.2 (cert f)) = true := by
    native_decide
  simpa using h

end FatTree.Sol.K12

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Sol FatTree.Sol.K12

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (X := network.init) (fun v => invN_empty v.val)
    targets 5 cert cert_ok _ ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Pred.route) ∈ targets := by
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
      simp only [isEdgeB, beq_iff_eq]
      exact hi
    obtain ⟨⟨x, hx, hxd⟩, _⟩ := hQ _ hmem
    exact ⟨x, hx, hxd⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    obtain ⟨l, hl, hlb⟩ := hF (a, b) hab
    have hl' : l ∈ (rt a).bgpLinks := hl
    have hne := ((facts.routers a.val _ (getElem?_fin a)).links l hl').ne
    have hba : a ≠ b := fun h => hne (by rw [hlb, ← h])
    refine ⟨?_, (a, b), hab, ?_⟩
    · rcases hx with rfl | rfl
      · exact hba
      · exact fun h => hba h.symm
    · rcases hx with rfl | rfl <;> simp [IndexedCBGraph.sameLink]

end FatTree.Plain.K12
