import LeanBatfishLib

/-!
# Eventually stable properties of runs, one stage at a time

If a per-router property `A` holds of every router from some time on, and an update of
router `i` on states that all satisfy `A` gives a state satisfying `B i`, then under a fair
schedule `B` holds of every router from some time on.
-/

namespace Trial

open LeanBatfish.Theory

/-- Finitely many eventually-true facts are eventually true together. -/
theorem fin_eventually {n : Nat} (P : Fin n → Nat → Prop)
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) : ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have key : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ hi => by cases hi⟩
    | cons a l ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := key (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

theorem eventually_step {n : Nat} (S : System n) (ψ : Schedule n) (hfair : ψ.Fair)
    (env : S.Env) (X : S.States) (A B : Fin n → S.State → Prop)
    (hA : ∃ T, ∀ t, T ≤ t → ∀ k, A k (S.run ψ env X t k))
    (hAB : ∀ i (Y : S.States) t, (∀ k, A k (Y k)) → B i (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → ∀ i, B i (S.run ψ env X t i) := by
  obtain ⟨TA, hTA⟩ := hA
  apply fin_eventually
  intro i
  obtain ⟨T1, hT1⟩ := fin_eventually (fun k s => TA ≤ ψ.dataTime s i k)
    (fun k => hfair.2 i k TA)
  obtain ⟨a, ha, hact⟩ := hfair.1 i T1
  suffices hj : ∀ j, B i (S.run ψ env X (a + j) i) by
    refine ⟨a, fun t ht => ?_⟩
    have := hj (t - a)
    rwa [show a + (t - a) = t by omega] at this
  intro j
  induction j with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, a = s + 1 := ⟨a - 1, by omega⟩
    rw [System.run]
    simp only [hact, if_true]
    exact hAB i _ _ fun k => hTA _ (hT1 _ (by omega) k) k
  | succ j ih =>
    rw [show a + (j + 1) = (a + j) + 1 by omega, System.run]
    dsimp only
    split
    · exact hAB i _ _ fun k => hTA _ (hT1 _ (by omega) k) k
    · exact ih

end Trial
