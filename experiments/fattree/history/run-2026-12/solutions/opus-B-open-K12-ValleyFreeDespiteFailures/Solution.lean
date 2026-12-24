import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 12 pods under the policy `open`

The CB-graph `VF.G` (`Graph.lean`) has, for every edge router, six link-disjoint chains from
`edge0_0` to its predicate `sel` (checked by `chainsOk`), so `SystemCBGraph.eventuallyStable_chains`
gives eventual stability whichever 5 links fail. The requirement follows from the invariant
(every route for the destination is among `U`, all valley-free) and from `sel` at the edge
routers.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph VF

attribute [local irreducible] FatTree.Open.K12.network

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  haveI : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)
  refine G.eventuallyStable_chains (X := network.init) (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩)
    targets 5 cert chains_check _ ?_ (bothWays network F) F hk ?_
  · -- The requirement, from the invariants and `sel` at the edge routers.
    intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, Idx.sel) ∈ targets := by
        simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          Prod.mk.injEq, and_true]
        exact ⟨i, by simpa [isEdgeB, IsEdge] using hi, rfl⟩
      obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
      exact ⟨r, hr, hrn⟩
    · obtain ⟨hrb, hrn⟩ := hr
      have hU := keeps_best (hY i).1 hrb hrn
      have hv := (u_ok hU (blk_iff.mpr hrn)).1
      unfold valleyB at hv
      split at hv
      · rename_i l hl
        simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
        obtain ⟨k, _, h1, h2⟩ := hv
        exact ⟨l, hl, upThenDown_of h1 h2⟩
      · cases hv
  · -- The failed links, in both directions, are among the links of `F`.
    intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF _ hij
    have hne : j ≠ i := fun h => (router_ok i).2.2.2.2.2.1 l hl (by rw [hs, h])
    rcases hx with rfl | rfl
    · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Open.K12
