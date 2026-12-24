import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Chains

/-!
# RF for the fat tree with 40 pods, policy `plain`, by a CB-graph

The CB-graph is `FatTree.Trial.graph` (see `CBG.lean`); its verification conditions hold for
any network that passes `FatTree.Trial.netCheck`, which the network passes by computation.
Every edge router's `sel` predicate ends 20 pairwise link-disjoint chains (found by
`findChains`, checked by `chainsOk`), so any 19 failed links leave one of them, and
`SystemCBGraph.eventuallyStable_chains` concludes.
-/

namespace FatTree.Plain.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph FatTree.Trial

/-- The index of `edge0_0`. -/
def org : Nat := 1200

/-- The connected route of `edge0_0` for the destination. -/
def cdst : Route := ((network.routers[org]!.base.find? (·.network == FatTree.dst))).getD default

theorem check : netCheck network org cdst = true := by native_decide

/-- The predicates to reach: `sel` of every edge router. -/
def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => FatTree.tier (FatTree.hostOf network i) == some 0).map
    (·, Idx.sel)

/-- The CB-roots and CB-edges, computed once. -/
def rootsC : List (Root network.size Idx) := rootsL network org
def edgesC : List (Edge network.size Idx) := edgesL network

/-- Where the chains are built from. -/
def cidx : ChainIndex := ChainIndex.make network edgesC

/-- The chains of each target (built by `ChainIndex.chains`; only their check is trusted). -/
def cert (f : Fin network.size × Idx) : List Chain :=
  cidx.chains network.size 40 (FatTree.hostOf network f.1)

theorem certOk :
    (targets.all fun f => chainsOk rootsC edgesC 19 f.1 f.2 (cert f)) = true := by
  native_decide

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine stable_of_chains check targets 19 cert
    (fun f hf => List.all_eq_true.mp certOk f hf) _ ?_ (bothWays network F) F hk ?_
  · intro Y hQ i hi
    have hmem : (i, Idx.sel) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Prod.mk.injEq,
        and_true]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
    obtain ⟨⟨y, hy, hyn, _⟩, _⟩ := hQ _ hmem
    exact ⟨y, hy, hyn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    obtain ⟨⟨k, hlf⟩, _, _⟩ := ((check_parts check).2.2 i i.isLt).links l hl
    have hne : i ≠ j := by
      intro h; apply hlf.ne; rw [hls, ← h]
    refine ⟨?_, (i, j), hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact Ne.symm hne
    · rcases hx with rfl | rfl <;> simp [sameLink]

end FatTree.Plain.K40
