import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Edges

/-!
# VF for the fat tree with 12 pods, policy `guarded`

Safety: every route a router may hold for the destination is among `Trial.U` (an invariant,
`Trial.inv_always`), and all of them are valley-free (`Trial.valleyCheck`). Liveness: every
edge router selects a route for the destination from some time on (`Trial.edge_live`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

theorem utdB_sound {l : List Nat} (h : utdB l = true) : FatTree.UpThenDown l := by
  unfold utdB at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem vfB_sound {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    FatTree.ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, utdB_sound h⟩
  · cases h

end FatTree.Guarded.K12.Trial

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hc := Trial.allChecks_ok
  obtain ⟨-, hvalley, -, -, -, -, -⟩ := Trial.checks_parts hc
  have hall : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (Trial.isEdgeB i = true → Trial.HasRoute (network.system.run ψ env network.init t i)) := by
    intro i
    by_cases he : Trial.isEdgeB i = true
    · obtain ⟨T, hT⟩ := Trial.edge_live F hF hk ψ hψ env henv i he
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := _root_.FatTree.Trial.uniform hall
  refine ⟨T, fun t ht => ⟨?_, ?_⟩⟩
  · intro i hi
    have he : Trial.isEdgeB i = true := by
      unfold Trial.isEdgeB; rw [show FatTree.tier (FatTree.hostOf network i) = some 0 from hi]; rfl
    obtain ⟨b, hb, hbn⟩ := hT t ht i he
    exact ⟨b, hb, hbn⟩
  · intro i r ⟨hr, hrn⟩
    have hinv := Trial.inv_always hc ψ env henv t i
    have hblk : Trial.blk r.network = true := by simp [Trial.blk, hrn]
    have hrU := (Every.ofKeeps hinv.1).2.2.1 r hr hblk
    unfold Trial.valleyCheck at hvalley
    have := Array.all_eq_true'.mp (List.all_eq_true.mp hvalley i (List.mem_finRange i)) r hrU
    simp only [hblk, Bool.not_true, Bool.false_or] at this
    exact Trial.vfB_sound this

end FatTree.Guarded.K12
