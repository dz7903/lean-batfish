import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Live

/-!
# VF for the fat tree with 4 pods, policy `irregular`

Safety (every selected route for the destination is valley-free) is an invariant
(`Trial.inv_run`, `Trial.valleyFree_of`); liveness (every edge router eventually selects a
route for the destination) follows the routes from `edge0_0` over working links
(`Trial.live`), and a computed check shows that every edge router is reached for every
failed link (`Trial.failuresOk_ok`). See `NOTES.md`.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model Trial

theorem edges_of (F : List (Fin network.size × Fin network.size)) (h : edgesOk F = true)
    (i : Fin network.size) (hi : IsEdge network i) : i.val ∈ goodList F 4 := by
  unfold edgesOk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [i.isLt, dite_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  rcases this with h | h
  · exact absurd hi h
  · simpa using h

theorem edges_all (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) : edgesOk F = true := by
  have h := failuresOk_ok
  simp only [failuresOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  match F, hk with
  | [], _ => exact h.1
  | [(a, b)], _ =>
    have := h.2 a.val a.isLt b.val b.isLt
    simp only [a.isLt, b.isLt, and_self, dite_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h' | h'
    · rw [linkB_of (hF (a, b) (by simp))] at h'; cases h'
    · exact h'

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hedges := edges_of F (edges_all F hF hk)
  have hall := evf_list (fun (i : Fin network.size) t =>
      IsEdge network i → ∃ r, Selects (network.system.run ψ env network.init t i) r)
    (List.finRange network.size) (fun i _ => by
      by_cases he : IsEdge network i
      · refine evf_mono (live F hF ψ hψ env henv 4 i.val i.isLt (hedges i he)) fun t hg _ => ?_
        obtain ⟨b, hb, hbn, _⟩ := hg
        exact ⟨b, hb, hbn⟩
      · exact ⟨0, fun _ _ h => absurd h he⟩)
  obtain ⟨T, hT⟩ := hall
  exact ⟨T, fun t ht => ⟨fun i hi => hT t ht i (List.mem_finRange i) hi,
    fun i r hr => valleyFree_of i _ (inv_run ψ env henv t i) r hr⟩⟩

end FatTree.Irregular.K4
