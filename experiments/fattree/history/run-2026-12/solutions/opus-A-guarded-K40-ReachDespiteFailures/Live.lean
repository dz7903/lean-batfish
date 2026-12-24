import LeanBatfishLib

/-!
# Liveness along runs

Generic facts about runs: a property that every update of a router establishes (from some
time on) eventually holds forever.
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- If from time `T₁` on every update of router `i` gives a state satisfying `Q`, and `i`
updates infinitely often, then `Q` holds of `i` from some time on. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (hlive : ψ.Live i)
    (h : ∃ T₁, ∀ t, T₁ ≤ t → ψ.active (t + 1) i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨T₁, hT⟩ := h
  obtain ⟨t', ht', hact⟩ := hlive T₁
  have key : ∀ d, Q (S.run ψ env X (t' + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
      rw [Nat.add_zero, run_succ, hact]
      exact hT s (by omega) hact
    | succ d ih =>
      rw [← Nat.add_assoc, run_succ]
      split
      · rename_i ha; exact hT _ (by omega) ha
      · exact ih
  refine ⟨t', fun t ht => ?_⟩
  have := key (t - t')
  rwa [Nat.add_sub_cancel' ht] at this

/-- If router `i` reads `k` over a working link, and `P` holds of `k` from some time on, then
from some time on every update of `i` reads a state of `k` satisfying `P`. -/
theorem fresh_reads (ψ : Schedule n) (env : S.Env) (X : S.States) (i k : Fin n)
    (P : S.State → Prop) (hfresh : ψ.Fresh i k)
    (hP : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t k)) :
    ∃ T₁, ∀ t, T₁ ≤ t → P (S.run ψ env X (ψ.dataTime (t + 1) i k) k) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨t', ht'⟩ := hfresh T
  exact ⟨t', fun t ht => hT _ (ht' (t + 1) (by omega))⟩

end FatTree.Guarded.K40.Trial
