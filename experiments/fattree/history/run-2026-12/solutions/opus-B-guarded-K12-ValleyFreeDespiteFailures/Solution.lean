import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 12 pods under `guarded`

By the CB-graph `Proof.G` (`SystemCBGraph`): its invariant bounds what each router may hold
for the destination by computed lists of routes, all valley-free; its CB-edges carry a route
for the destination down the fabric; and every edge router ends 6 link-disjoint chains, so it
keeps a route whichever 5 links fail (`SystemCBGraph.eventuallyStable_chains`).
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine Proof.G.eventuallyStable_chains (X := network.init) (fun v => Proof.inv_empty v)
    Proof.targets 5 Proof.cert Proof.chains_ok _ Proof.requirement (bothWays network F) F hk ?_
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  have hne := Proof.link_ne (hF _ hij)
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTree.Guarded.K12
