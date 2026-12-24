import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Proof

/-!
# V. Every router reaches the destination along a valley-free path (4 pods, policy `guarded`)

See `NOTES.md` for the approach.
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

theorem utd_of {l : List Nat} (h : utdB l = true) : UpThenDown l := by
  simp only [utdB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin N.size} {r : Route} (hr : r ∈ Uf i.val) (hn : r.network = dst) :
    FatTree.ValleyFree N i r := by
  have h := vfOk_true
  simp only [vfOk, List.all_eq_true] at h
  have h := Array.all_eq_true'.mp (h i (List.mem_finRange i)) r hr
  simp only [hn, bne_self_eq_false, Bool.false_or] at h
  unfold vfRouteB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, utd_of h⟩
  · cases h

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := Trial.stage ψ hψ env henv 5
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨hinv, _, hgood⟩ := hT t ht i
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hc, _⟩ := hgood (Trial.routerFacts i).depthLt
    exact ⟨r, hr, Trial.candB_dst hc⟩
  · rintro r ⟨hr, hn⟩
    exact Trial.valleyFree_of (Trial.mem_Uf hinv hr hn) hn

end FatTree.Guarded.K4
