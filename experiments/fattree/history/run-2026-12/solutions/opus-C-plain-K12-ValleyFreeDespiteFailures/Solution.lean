import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 12 pods under the policy `plain`

The property is concluded from the CB-graph `Sol.G` (`Graph.lean`) by
`SystemCBGraph.eventuallyStable_chains`: each edge router's converged predicate ends six
link-disjoint chains of CB-edges (checked by computation), so five failed links leave one.
The invariant and the converged predicates are symbolic (`Defs.lean`); the conditions on the
routes the links carry are proved by the SMT solver (`Keep.lean`, `Deliv.lean`, `Sent.lean`).
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option maxRecDepth 100000 in
theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  refine Sol.G.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty)
    Sol.targets 5 Sol.cert Sol.cert_ok _ ?_ (bothWays network F) F hk ?_
  · -- The requirement follows from the invariants and the edge routers' converged predicates.
    intro Y hY hQ i hi
    have hq : Sol.Qconv i (Y i) := by
      refine hQ (i, .conv) ?_
      simp only [Sol.targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Prod.mk.injEq, and_true, exists_eq_right]
      exact hi
    have hinv : KeepsBlockP Sol.block (Sol.P i) (Y i) := hY i
    rcases Sol.edge_kinds i hi with hk0 | hk0 | hk0
    · unfold Sol.Qconv at hq
      rw [if_pos hk0] at hq
      obtain ⟨y, hy, hyn, -⟩ := hq
      refine ⟨⟨y, hy, hyn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
      have := (Every.ofKeepsP hinv).2.2.1 r hr (by show Sol.block r.network = true; simp [Sol.block, hrn])
      unfold Sol.P at this
      rw [hk0] at this
      exact Sol.vf_e0 hi fun a ha => (this.2 a ha).1
    · unfold Sol.Qconv at hq
      rw [if_neg (by rw [hk0]; decide)] at hq
      obtain ⟨-, ⟨y, hy, -, hyn⟩, hall, -⟩ := hq
      refine ⟨⟨y, hy, hyn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
      have := hall r hr hrn
      rw [hk0] at this
      exact Sol.vf_e0x hi this
    · unfold Sol.Qconv at hq
      rw [if_neg (by rw [hk0]; decide)] at hq
      obtain ⟨-, ⟨y, hy, -, hyn⟩, hall, -⟩ := hq
      refine ⟨⟨y, hy, hyn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
      have := hall r hr hrn
      rw [hk0] at this
      exact Sol.vf_ep hi this
  · -- The failed links, both ways, are among the five links `F`, between distinct routers.
    intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF (i, j) hij
    have hne : i ≠ j := by
      intro h
      exact (Sol.link_facts i l hl).2.2.2.2 (by rw [hs, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [IndexedCBGraph.sameLink]⟩

end FatTree.Plain.K12
