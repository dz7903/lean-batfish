import LeanBatfish

/-!
# Eventually, under a schedule

Generic facts about runs (`LeanBatfish.Theory.System.run`):

* `run_succ`: one step of a run;
* `eventually_of_active`: a property that every update of a live router establishes after some
  time holds of the router from some time on;
* `eventually_fresh`: on a working link, what a router reads is eventually as recent as wanted;
* `eventually_all`: finitely many eventual properties hold together eventually.
-/

namespace LeanBatfish.Theory

namespace System

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [run]

theorem eventually_of_active (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (hlive : ψ.Live i) (Q : S.State → Prop) (T : Nat)
    (h : ∀ t, T ≤ t → ψ.active (t + 1) i = true → Q (S.run ψ env X (t + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t0, ht0, hact⟩ := hlive T
  refine ⟨t0, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
  induction d with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t0 = s + 1 := ⟨t0 - 1, by omega⟩
    rw [Nat.add_zero, hs]
    exact h s (by omega) (hs ▸ hact)
  | succ d ih =>
    have ih := ih (by omega)
    rw [← Nat.add_assoc]
    by_cases ha : ψ.active (t0 + d + 1) i = true
    · exact h (t0 + d) (by omega) ha
    · rw [run_succ]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem eventually_fresh {ψ : Schedule n} {i k : Fin n} (h : ψ.Fresh i k) (T : Nat) :
    ∃ t', ∀ s, t' ≤ s → T ≤ ψ.dataTime s i k := h T

theorem eventually_all {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

end System

end LeanBatfish.Theory
