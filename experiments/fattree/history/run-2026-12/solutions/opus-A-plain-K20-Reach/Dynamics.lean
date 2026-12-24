import LeanBatfishLib

/-!
# Eventually-always properties of runs under fair schedules
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish.Theory

/-- A property that holds eventually always for each of finitely many indices holds
eventually always for all of them. -/
theorem uniform {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  induction n with
  | zero => exact ⟨0, fun _ _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨T1, h1⟩ := ih (P := fun i => P i.castSucc) (fun i => h _)
    obtain ⟨T2, h2⟩ := h (Fin.last n)
    refine ⟨max T1 T2, fun t ht i => ?_⟩
    cases i using Fin.lastCases with
    | last => exact h2 t (by omega)
    | cast j => exact h1 t (by omega) j

/-- If `P` holds of every router eventually always, and an update reading states that all
satisfy `P` gives a state satisfying `Q`, then `Q` holds of every router eventually always. -/
theorem eventually_step {n : Nat} (S : System n) {ψ : Schedule n} (hfair : ψ.Fair)
    {Adm : Fin n → S.Input → Prop} {env : S.Env} (henv : ∀ t i, Adm i (env t i)) (X0 : S.States)
    {P Q : Fin n → S.State → Prop}
    (hP : ∃ T, ∀ t, T ≤ t → ∀ k, P k (S.run ψ env X0 t k))
    (hupd : ∀ i (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → Q i (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i (S.run ψ env X0 t i) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T1, hT1⟩ : ∃ T1, ∀ s, T1 ≤ s → ∀ i k, T ≤ ψ.dataTime s i k :=
    uniform fun i => uniform fun k => hfair.2 i k T
  -- After `T1`, an update gives a state satisfying `Q`.
  have hrun : ∀ t i, T1 ≤ t + 1 →
      S.run ψ env X0 (t + 1) i = if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X0 t i := by
    intro t i _
    rw [System.run]
  have hupd' : ∀ t i, T1 ≤ t + 1 → ψ.active (t + 1) i = true → Q i (S.run ψ env X0 (t + 1) i) := by
    intro t i ht ha
    rw [hrun t i ht, if_pos ha]
    exact hupd i _ _ (henv _ _) fun k => hT _ (hT1 _ ht i k) k
  apply uniform
  intro i
  obtain ⟨t'', ht'', ha⟩ := hfair.1 i T1
  refine ⟨t'', fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hact : ψ.active (t + 1) i = true
    · exact hupd' t i (by omega) hact
    · rcases Nat.lt_or_ge t t'' with hlt | hge
      · have : t + 1 = t'' := by omega
        subst this
        exact absurd ha hact
      · rw [hrun t i (by omega), if_neg hact]
        exact ih hge

end FatTree.Plain.K20.Proof
