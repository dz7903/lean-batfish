import LeanBatfish

/-!
# Runs under fair schedules
-/

namespace FT

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (s : Nat) (i : Fin n) :
    S.run ψ env X (s + 1) i = if ψ.active (s + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i)
    else S.run ψ env X s i := by
  rw [System.run]

/-- If every update after `T` gives `Q`, then `Q` holds from some time on. -/
theorem ev_of_updates {ψ : Schedule n} (hf : ψ.Fair) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (T : Nat)
    (h : ∀ s, T ≤ s → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i)) :
    ∃ T', ∀ s, T' ≤ s → Q (S.run ψ env X s i) := by
  obtain ⟨t', ht', hact⟩ := hf.1 i T
  refine ⟨t', fun s hs => ?_⟩
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hst : t' ≤ s
    · by_cases ha : ψ.active (s + 1) i = true
      · exact h s (by omega) ha
      · rw [run_succ, if_neg ha]; exact ih hst
    · have : t' = s + 1 := by omega
      subst this
      exact h s (by omega) hact

/-- What a router reads of another eventually comes from after any given time. -/
theorem reads_after {ψ : Schedule n} (hf : ψ.Fair) (i k : Fin n) (T : Nat) :
    ∃ T', ∀ s, T' ≤ s → T ≤ ψ.dataTime s i k := hf.2 i k T

theorem exists_bound (P : Nat → Nat → Prop) :
    ∀ m, (∀ x < m, ∃ T, ∀ s, T ≤ s → P x s) → ∃ T, ∀ x < m, ∀ s, T ≤ s → P x s := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro h
    obtain ⟨T1, h1⟩ := ih (fun x hx => h x (by omega))
    obtain ⟨T2, h2⟩ := h m (by omega)
    refine ⟨max T1 T2, fun x hx s hs => ?_⟩
    by_cases hxm : x < m
    · exact h1 x hxm s (by omega)
    · have : x = m := by omega
      subst this
      exact h2 s (by omega)

end FT
