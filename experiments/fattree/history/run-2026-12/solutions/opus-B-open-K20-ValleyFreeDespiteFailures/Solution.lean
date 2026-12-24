import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Checked

/-!
# VF for the fat tree with 20 pods, policy `open`

The property is concluded from the CB-graph `VF.graph` by `SystemCBGraph.eventuallyStable_chains`:
every edge router's `sel` predicate ends 10 link-disjoint chains of CB-edges from the root at
`edge0_0` (checked by computation), so any 9 failed links leave one of them.
-/

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Open.K20.network

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  have hc := VF.checks_of VF.allChecks_true
  refine (VF.graph hc).eventuallyStable_chains (X := network.init)
    (fun _ => ⟨keepsBlock_empty, VF.allFwd_empty⟩) VF.targets 9 VF.cert (VF.cert_ok hc) _
    (VF.requirement hc) (bothWays network F) F hk ?_
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hls⟩ := hF _ hij
  have hne : i ≠ j := by
    intro h
    have := (hc.sender i l hl).2
    rw [hls, h] at this
    exact this rfl
  refine ⟨?_, (i, j), hij, ?_⟩
  · rcases hx with rfl | rfl
    · exact hne
    · exact Ne.symm hne
  · rcases hx with rfl | rfl <;> simp [sameLink]

end FatTree.Open.K20
