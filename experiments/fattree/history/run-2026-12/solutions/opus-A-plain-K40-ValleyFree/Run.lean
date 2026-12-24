import LeanBatfishLib

/-!
# Eventually, under fair schedules

If from some time on every router's state satisfies `R`, and an update that reads states
satisfying `R` gives a state satisfying `Q`, then from some later time on every router's state
satisfies `Q`.
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Theory

/-- A uniform bound for finitely many eventual properties. -/
theorem eventually_all {n : Nat} {P : Fin n → Nat → Prop}
    (h : ∀ i, ∃ T, ∀ s, T ≤ s → P i s) : ∃ T, ∀ s, T ≤ s → ∀ i, P i s := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ s, T ≤ s → ∀ i ∈ l, P i s by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun s hs i => hT s hs i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun s hs i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 s (by omega)
    · exact h1 s (by omega) i hi

theorem eventually_step {n : Nat} (S : System n) (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env)
    (X : S.States) (R Q : Fin n → S.State → Prop) (T : Nat)
    (hR : ∀ s, T ≤ s → ∀ k, R k (S.run ψ env X s k))
    (hstep : ∀ t i (Y : S.States), (∀ k, R k (Y k)) → Q i (S.update i Y (env t i))) :
    ∃ T', ∀ s, T' ≤ s → ∀ i, Q i (S.run ψ env X s i) := by
  apply eventually_all
  intro i
  obtain ⟨t1, ht1⟩ := eventually_all (P := fun k s => T ≤ ψ.dataTime s i k)
    (fun k => hψ.2 i k T)
  obtain ⟨ta, hta, hact⟩ := hψ.1 i t1
  refine ⟨ta, fun s hs => ?_⟩
  induction s with
  | zero => omega
  | succ s ih =>
    rw [System.run]
    dsimp only
    split
    · exact hstep _ i _ fun k => hR _ (ht1 (s + 1) (by omega) k) k
    · rename_i hna
      by_cases hse : ta = s + 1
      · subst hse; exact absurd hact hna
      · exact ih (by omega)

end FatTree.VF
