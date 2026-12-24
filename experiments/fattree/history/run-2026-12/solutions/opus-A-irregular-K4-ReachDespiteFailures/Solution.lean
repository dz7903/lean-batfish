import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# RF for the fat tree with 4 pods, policy `irregular`

See `NOTES.md` for the approach.
-/

namespace FatTree.Irregular.K4

open LeanBatfish LeanBatfish.Model FatTreeTrial

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  obtain ⟨hlive, hfr⟩ := hψ
  have key : ∃ fail : Nat × Nat, fail.1 < 21 ∧ fail.2 < 21 ∧ fail.1 ≠ fail.2 ∧
      ∀ u v : Fin network.size, failed fail u.val v.val = false → (u, v) ∉ bothWays network F := by
    match F, hF, hk with
    | [], _, _ => exact ⟨(20, 0), by decide, by decide, by decide, fun u v _ => by simp [bothWays]⟩
    | [(a, b)], hF, _ =>
      have hab : a.val ≠ b.val := by
        obtain ⟨l, hl, hlb⟩ := hF (a, b) (by simp)
        have := checkNoSelfLink_ok
        simp only [checkNoSelfLink, List.all_eq_true, Array.all_eq_true', bne_iff_ne] at this
        have := this a (List.mem_finRange a) l hl
        intro h; exact this (hlb.trans h.symm)
      have hsz : network.size = 20 := by native_decide
      refine ⟨(a.val, b.val), by have := a.isLt; simp only at this ⊢; omega,
        by have := b.isLt; simp only at this ⊢; omega, hab,
        fun u v h hm => ?_⟩
      simp only [bothWays, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      simp only [failed, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq] at h
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h.1 ⟨rfl, rfl⟩
      · exact h.2 ⟨rfl, rfl⟩
    | _ :: _ :: _, _, hk => simp at hk
  obtain ⟨fail, ha, hb, hne, hnf⟩ := key
  have hfresh : ∀ u v : Fin network.size, failed fail u.val v.val = false → ψ.Fresh v u :=
    fun u v h => hfr u v (hnf u v h)
  have hreach := checkReach_ok
  simp only [checkReach, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, List.contains_eq_mem, decide_eq_true_eq] at hreach
  have hall : ∀ i ∈ List.finRange network.size, EvAlways fun t =>
      IsEdge network i → ∃ r, Selects (network.system.run ψ env network.init t i) r := by
    intro i _
    by_cases he : IsEdge network i
    · have hm : i.val ∈ reachIter fail 6 := by
        rcases hreach fail.1 ha fail.2 hb i (List.mem_finRange i) with h | h
        · exact absurd he h
        · exact h
      obtain ⟨T, hT⟩ := ev_closure ψ env henv fail hne hlive hfresh 6 i hm
      exact ⟨T, fun t ht _ => by
        obtain ⟨b, hb, hbn, _⟩ := hT t ht
        exact ⟨b, hb, hbn⟩⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := evAlways_list _ _ hall
  exact ⟨T, fun t ht i hi => hT i (List.mem_finRange i) t ht hi⟩

end FatTree.Irregular.K4
