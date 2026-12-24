import LeanBatfishLib

/-!
# Liveness under fair schedules

A router whose updates give a state satisfying `P` whenever what it reads satisfies `Q`
eventually satisfies `P` forever, once `Q` holds forever of the states it reads.
-/

namespace Trial

open LeanBatfish LeanBatfish.Theory

/-- Finitely many "eventually forever" facts hold together from one time on. -/
theorem uniform {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ k, ∃ T, ∀ t, T ≤ t → P k t) :
    ∃ T, ∀ k, ∀ t, T ≤ t → P k t := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ k ∈ l, ∀ t, T ≤ t → P k t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun k => hT k (List.mem_finRange k)⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨Ta, hTa⟩ := h a
    refine ⟨max T Ta, fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hTa t (by omega)
    · exact hT k hk t (by omega)

variable {n : Nat} (S : System n)

/-- **Liveness step.** -/
theorem eventually_of_reads (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (Q : Fin n → S.State → Prop) (P : S.State → Prop)
    (hQ : ∃ T, ∀ t, T ≤ t → ∀ k, Q k (S.run ψ env X t k))
    (hstep : ∀ (Y : S.States) (t : Nat), (∀ k, Q k (Y k)) → P (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := hQ
  obtain ⟨T1, hT1⟩ := uniform (fun k s => T ≤ ψ.dataTime s i k) fun k => hψ.2 i k T
  obtain ⟨t2, ht2, hact⟩ := hψ.1 i T1
  have key : ∀ s, T1 ≤ s + 1 → ψ.active (s + 1) i = true →
      P (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [System.run]
    simp only [ha, ite_true]
    exact hstep _ _ fun k => hT _ (hT1 k _ hs) k
  refine ⟨t2, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ha : ψ.active (t + 1) i = true
    · exact key t (by omega) ha
    · have ht' : t2 ≤ t := by
        rcases Nat.lt_or_ge t t2 with h | h
        · exfalso
          have : t2 = t + 1 := by omega
          subst this; rw [hact] at ha; exact ha rfl
        · exact h
      rw [System.run]
      simp only [ha]
      exact ih ht'

end Trial
