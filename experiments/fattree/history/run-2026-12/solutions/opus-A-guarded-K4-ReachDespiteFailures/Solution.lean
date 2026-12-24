import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Liveness

/-!
# RF. Every edge router reaches the destination when links fail (4 pods, policy `guarded`)

See `NOTES.md` for the argument: a block invariant bounds the routes for the destination,
and a liveness argument along computed paths of working links (`Liveness.lean`) shows that
every edge router eventually always selects one.
-/

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model

open Sol in
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hfin := finalCheck_ok
  simp only [finalCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Array.all_eq_true'] at hfin
  obtain ⟨hnone, hsome⟩ := hfin
  -- The failed link, if any.
  obtain ⟨Fo, hself, hnot, hgood⟩ : ∃ Fo : Option (Nat × Nat), (∀ u, failedB Fo u u = false) ∧
      (∀ u v : Fin network.size, failedB Fo u.val v.val = false → (u, v) ∉ bothWays network F) ∧
      edgesGood Fo = true := by
    match F, hF, hk with
    | [], _, _ => exact ⟨none, fun _ => rfl, fun _ _ _ h => by simp [bothWays] at h, hnone⟩
    | [(a, b)], hF, _ =>
      obtain ⟨l, hl, hlb⟩ := hF (a, b) (by simp)
      have hne := ((routerFacts a).links l hl).1
      refine ⟨some (a.val, b.val), fun u => ?_, fun u v h hm => ?_, ?_⟩
      · have hab : a.val ≠ b.val := fun h => hne (hlb.trans h.symm)
        simp only [failedB]
        by_cases hu : u = a.val
        · subst hu; simp [hab]
        · simp [hu]
      · simp only [bothWays, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [failedB] at h
      · have := hsome a.val a.isLt l (by rw [getD_fin]; exact hl)
        rwa [hlb] at this
    | _ :: _ :: _, _, hk => simp at hk
  have hfresh : ∀ u v : Fin network.size, failedB Fo u.val v.val = false → ψ.Fresh v u :=
    fun u v h => hψ.2 u v (hnot u v h)
  simp only [edgesGood, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hgood
  obtain ⟨T, hT⟩ := ev_all (fun i t => IsEdge network i →
      Has (network.system.run ψ env network.init t i)) fun i => by
    by_cases he : IsEdge network i
    · have hg : good Fo 6 i = true := by
        rcases hgood i with h | h
        · exact absurd he h
        · exact h
      obtain ⟨T, hT⟩ := live ψ env Fo hself hψ.1 hfresh henv 6 i hg
      exact ⟨T, fun t ht _ => (hT t ht).1⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  refine ⟨T, fun t ht i hi => ?_⟩
  obtain ⟨r, hr, hn⟩ := hT t ht i hi
  exact ⟨r, hr, hn⟩

end FatTree.Guarded.K4
