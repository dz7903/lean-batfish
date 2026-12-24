import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 4 pods, policy `guarded`

Valley-freedom is an invariant (`Trial.vf_of_inv`, from the block invariant `Trial.inv_run`).
Every edge router eventually selects a route for the destination forever: the routers reached
from `edge0_0` along working links that surely carry the route (`Trial.reach_ev`) include every
edge router for each set of at most one failed link (`Trial.coverAll`).
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hnoself : ∀ a, ¬ Link network a a := by
    intro a ⟨l, hl, hs⟩
    have h := Trial.checks.2.2.2.2.1
    simp only [Trial.noSelf, List.all_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at h
    exact h a (List.mem_finRange a) l hl hs
  have hself : ∀ i, (i, i) ∉ bothWays network F := by
    intro i hm
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hm
    obtain ⟨⟨a, b⟩, hab, h⟩ := hm
    have hl := hF (a, b) hab
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hnoself _ hl
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hnoself _ hl
  have hcov : Trial.coversB F = true := by
    have h := Trial.checks.2.2.2.2.2.2.2.2.2.2
    simp only [Trial.coverAll, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    match F, hk, hF with
    | [], _, _ => exact h.1
    | [(a, b)], _, hF =>
      rcases h.2 a (List.mem_finRange a) b (List.mem_finRange b) with h | h
      · subst h
        exact absurd (hF (a, a) (by simp)) (hnoself a)
      · exact h
  have hedge : ∀ e : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network e → Trial.Sel e.val (network.system.run ψ env network.init t e)) := by
    intro e
    by_cases he : IsEdge network e
    · have hr : e.val ∈ Trial.reachN (Trial.flOf F) 6 := by
        simp only [Trial.coversB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hcov
        rcases hcov e (List.mem_finRange e) with h | h
        · exact absurd he h
        · exact h
      obtain ⟨T, hT⟩ := Trial.reach_ev F ψ hψ hself env henv 6 e hr
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := FatTreeTrial.eventually_forall_fin hedge
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hs =>
    Trial.vf_of_inv i _ (Trial.inv_run ψ env henv t i) r hs⟩⟩
  obtain ⟨r, hr, hrn, _⟩ := hT t ht i hi
  exact ⟨r, hr, hrn⟩

end FatTree.Guarded.K4
