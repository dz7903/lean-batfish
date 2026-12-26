import experiments.fattree.runs.trial.Live

/-!
# Runs: what holds at every update after some time holds from some time on
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Theory

theorem run_active {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (t : Nat) (i : Fin n) (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)
    (t : Nat) (i : Fin n) (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

/-- If every update of a live router after time `T` gives a state with `P`, then from some time
on its state has `P`. -/
theorem eventually_of_updates {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env)
    (X : S.States) (i : Fin n) (hlive : ψ.Live i) (P : S.State → Prop) (T : Nat)
    (h : ∀ t, T ≤ t → ψ.active (t + 1) i = true → P (S.run ψ env X (t + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  obtain ⟨t0, rfl⟩ : ∃ t0, t1 = t0 + 1 := ⟨t1 - 1, by omega⟩
  refine ⟨t0 + 1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ha : ψ.active (t + 1) i = true
    · exact h t (by omega) ha
    · rcases Nat.lt_or_ge t (t0 + 1) with hlt | hge
      · have : t = t0 := by omega
        subst this; exact absurd hact ha
      · rw [run_inactive S ψ env X t i (by simpa using ha)]
        exact ih hge

/-- Reads over a working link eventually see states from after any given time. -/
theorem fresh_after {n : Nat} {ψ : Schedule n} {i k : Fin n} (h : ψ.Fresh i k) (T : Nat) :
    ∃ t', ∀ s, t' ≤ s → T ≤ ψ.dataTime s i k := h T

end FatTree.Exits.K4.Trial
