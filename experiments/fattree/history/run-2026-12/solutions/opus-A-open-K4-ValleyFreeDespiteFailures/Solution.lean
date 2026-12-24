import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Live

/-!
# VF for the fat tree with 4 pods under the policy `open`

See `NOTES.md` for the proof's outline.
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  -- A failed link is between two different routers.
  have hne : ∀ l ∈ F, l.1 ≠ l.2 := by
    intro l hl heq
    obtain ⟨b, hb, hbs⟩ := hF l hl
    exact (Trial.link_ok l.1 hb).2 (by rw [hbs, heq])
  have hself : ∀ i : Fin network.size, (i, i) ∉ bothWays network F := by
    intro i hi
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
    obtain ⟨⟨u, v⟩, hl, h⟩ := hi
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      exact hne _ hl (by simp only []; rw [← h.1, ← h.2])
    · simp only [Prod.mk.injEq] at h
      exact hne _ hl (by simp only []; rw [← h.1, ← h.2])
  -- Under these failures, every edge router is in `reach`.
  have hreach : Trial.reachOK F = true := by
    have h := Trial.reach_ok
    simp only [Trial.reachCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, beq_iff_eq] at h
    match F, hk with
    | [], _ => exact h.1
    | [(u, v)], _ =>
      rcases h.2 u v with h | h
      · exact absurd h (hne (u, v) (by simp))
      · exact h
  have hedge : ∀ i, ∃ T, ∀ t, T ≤ t → IsEdge network i →
      ∃ r, Selects (network.system.run ψ env network.init t i) r := by
    intro i
    by_cases he : Trial.isEdgeB i = true
    · have hi : i ∈ Trial.reach F 4 := by
        simp only [Trial.reachOK, List.all_eq_true, List.mem_finRange, true_implies,
          Bool.or_eq_true, Bool.not_eq_true'] at hreach
        rcases hreach i with h | h
        · rw [he] at h; cases h
        · exact List.contains_iff_mem.mp h
      obtain ⟨T, hT⟩ := Trial.reach_good F hψ henv hself 4 i hi
      refine ⟨T, fun t ht _ => ?_⟩
      obtain ⟨r, hr, hrn, -, -⟩ := hT t ht
      exact ⟨r, hr, hrn⟩
    · refine ⟨0, fun t _ hi => absurd ?_ he⟩
      simp only [Trial.isEdgeB, beq_iff_eq]
      exact hi
  obtain ⟨T, hT⟩ := Trial.eventually_all hedge
  refine ⟨T, fun t ht => ⟨fun i hi => hT t ht i hi, fun i r hr => ?_⟩⟩
  exact Trial.valleyFree_inv (Trial.inv_run ψ env henv t i) hr

end FatTree.Open.K4
