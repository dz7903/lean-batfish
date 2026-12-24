import LeanBatfish

/-!
# Eventual properties of runs under fair schedules

`eventually_update`: if eventually every router satisfies `R`, and an update of router `j`
that reads states satisfying `R` gives a state satisfying `G`, then eventually `j` satisfies
`G` forever.
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

/-- Finitely many eventual properties hold together eventually. -/
theorem eventually_forall {Q : Fin n → Nat → Prop}
    (h : ∀ j, ∃ T, ∀ t, T ≤ t → Q j t) : ∃ T, ∀ t, T ≤ t → ∀ j, Q j t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ j ∈ l, Q j t := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact h2 t (by omega)
      · exact h1 t (by omega) j hj
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht j => hT t ht j (List.mem_finRange j)⟩

theorem eventually_update (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (j : Fin n) (R : Fin n → S.State → Prop) (G : S.State → Prop)
    (hR : ∃ T, ∀ t, T ≤ t → ∀ k, R k (S.run ψ env X t k))
    (hstep : ∀ t (Y : S.States), (∀ k, R k (Y k)) → G (S.update j Y (env t j))) :
    ∃ T, ∀ t, T ≤ t → G (S.run ψ env X t j) := by
  obtain ⟨T0, hT0⟩ := hR
  obtain ⟨T1, hT1⟩ := eventually_forall (n := n)
    (Q := fun k s => T0 ≤ ψ.dataTime s j k) (fun k => hψ.2 j k T0)
  obtain ⟨ta, hta, hact⟩ := hψ.1 j T1
  have key : ∀ m, G (S.run ψ env X (ta + m) j) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨t', ht'⟩ : ∃ t', ta = t' + 1 := ⟨ta - 1, by omega⟩
      rw [Nat.add_zero, ht', run]
      dsimp only
      rw [if_pos (ht' ▸ hact)]
      exact hstep _ _ fun k => hT0 _ (hT1 _ (by omega) k) k
    | succ m ih =>
      rw [← Nat.add_assoc, run]
      dsimp only
      split
      · exact hstep _ _ fun k => hT0 _ (hT1 _ (by omega) k) k
      · exact ih
  refine ⟨ta, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = ta + m := ⟨t - ta, by omega⟩
  exact key m

end LeanBatfish.Theory.System
