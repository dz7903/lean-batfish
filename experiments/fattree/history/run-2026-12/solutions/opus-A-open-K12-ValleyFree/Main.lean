import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Timing

/-!
# The property, for any network that passes the checks
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option maxHeartbeats 1000000

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  unfold upThenDownB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem valleyFree_of {M : Network} {i : Fin M.size} {u : Route} (h : vfB M i u = true) :
    FatTree.ValleyFree M i u := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

section
variable {M : Network} {T : Array (Array Route)} {R : Array Nat} (hall : allB M T R = true)
  (hstep : M.stepCheck = true)
  (ψ : Schedule M.size) (hfair : ψ.Fair) (env : M.system.Env)
  (henv : ∀ t i, FatTree.Open M i (env t i))

include hstep hfair henv in
theorem ready_eventually (i : Fin M.size) :
    ∃ T, ∀ t, T ≤ t → Ready M i (M.system.run ψ env M.init t i) := by
  refine eventually_of_updates M.system ψ env M.init (hfair.1 i) (Ready M i) 0 fun s _ hact => ?_
  rw [run_active M.system ψ env M.init hact]
  exact ready_update hstep i _ _ (henv _ _)

include hall hstep hfair henv in
theorem good_eventually : ∀ m (i : Fin M.size), rank R i.val = m →
    ∃ T, ∀ t, T ≤ t → Good (M.system.run ψ env M.init t i) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i hm
    obtain ⟨T1, hT1⟩ := ready_eventually hstep ψ hfair env henv i
    obtain ⟨t2, ht2⟩ := hfair.2 i i T1
    have hkeep := always_keeps hall hstep ψ env henv
    by_cases hi : i.val = origin
    · refine eventually_of_updates M.system ψ env M.init (hfair.1 i) Good t2 fun s hs hact => ?_
      rw [run_active M.system ψ env M.init hact]
      exact origin_step hall hstep i hi _ _ (henv _ _) (fun k => hkeep _ k)
        (hT1 _ (ht2 (s + 1) (by omega)))
    · have hp := predB_of hall
      simp only [predB, Array.all_eq_true'] at hp
      have hpi := hp _ (routers_mem i)
      rw [index_of hall i] at hpi
      simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Array.any_eq_true', Bool.and_eq_true,
        decide_eq_true_eq] at hpi
      obtain ⟨l, hl, hlive, hrank⟩ := hpi
      have hlt : l.sender < M.size := by
        unfold liveLinkB at hlive
        cases hk : M.routers[l.sender]? with
        | none => rw [hk] at hlive; cases hlive
        | some k => exact (Array.getElem?_eq_some_iff.mp hk).1
      obtain ⟨Tk, hTk⟩ := ih _ (hm ▸ hrank) ⟨l.sender, hlt⟩ rfl
      obtain ⟨t3, ht3⟩ := hfair.2 i ⟨l.sender, hlt⟩ Tk
      refine eventually_of_updates M.system ψ env M.init (hfair.1 i) Good (t2 + t3)
        fun s hs hact => ?_
      rw [run_active M.system ψ env M.init hact]
      exact live_step hall hstep i hi hl hlive hlt _ _ (henv _ _) (fun k => hkeep _ k)
        (hT1 _ (ht2 (s + 1) (by omega))) (hTk _ (ht3 (s + 1) (by omega)))

include hall hstep in
theorem valley_free_of_checks :
    M.system.EventuallyStable (FatTree.Open M) M.init (FatTree.ValleyFree.Requirement M) := by
  intro ψ hfair env henv
  obtain ⟨T0, hT0⟩ := uniform (P := fun i t => Good (M.system.run ψ env M.init t i))
    fun i => good_eventually hall hstep ψ hfair env henv _ i rfl
  refine ⟨T0, fun t ht i => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, hbn, _⟩ := hT0 i t ht
    exact ⟨b, hb, hbn⟩
  · rintro r ⟨hr, hrn⟩
    have hU := (Every.ofKeeps (always_keeps hall hstep ψ env henv t i)).2.2.1 r hr (blk_dst hrn)
    have hv := valleyB_of hall
    simp only [valleyB, List.all_eq_true, Array.all_eq_true'] at hv
    have := hv i (List.mem_finRange i) r hU
    simp only [blk_dst hrn, Bool.not_true, Bool.false_or] at this
    exact valleyFree_of this

end

end FatTree.Trial
