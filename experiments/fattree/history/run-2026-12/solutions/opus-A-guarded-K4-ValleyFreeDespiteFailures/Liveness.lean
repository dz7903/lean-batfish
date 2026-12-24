import LeanBatfishLib

/-!
# Eventually-forever properties of runs

If router `i` updates infinitely often, reads each of its dependencies over a link that works,
and each dependency eventually satisfies its predicate forever, then whenever an update made
from such readings gives `P`, `P` eventually holds of `i` forever.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- A common bound after which every dependency is read fresh enough. -/
theorem fresh_bound (ψ : Schedule n) (i : Fin n) (T : Fin n → Nat) :
    ∀ deps : List (Fin n), (∀ k ∈ deps, ψ.Fresh i k) →
      ∃ T', ∀ k ∈ deps, ∀ s, T' ≤ s → T k ≤ ψ.dataTime s i k
  | [], _ => ⟨0, by simp⟩
  | k :: ks, h => by
    obtain ⟨T1, h1⟩ := fresh_bound ψ i T ks (fun k hk => h k (List.mem_cons_of_mem _ hk))
    obtain ⟨T2, h2⟩ := h k List.mem_cons_self (T k)
    refine ⟨max T1 T2, fun k' hk' s hs => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact h2 s (by omega)
    · exact h1 k' hk' s (by omega)

theorem eventually_of_step (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (hlive : ψ.Live i) (deps : List (Fin n)) (hfresh : ∀ k ∈ deps, ψ.Fresh i k)
    (Q : Fin n → S.State → Prop)
    (hdeps : ∀ k ∈ deps, ∃ T, ∀ t, T ≤ t → Q k (S.run ψ env X t k))
    (P : S.State → Prop)
    (hstep : ∀ t, (∀ k ∈ deps, Q k (S.run ψ env X (ψ.dataTime (t + 1) i k) k)) →
      P (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  classical
  have hT : ∀ k, ∃ T, k ∈ deps → ∀ t, T ≤ t → Q k (S.run ψ env X t k) := by
    intro k
    by_cases hk : k ∈ deps
    · obtain ⟨T, hT⟩ := hdeps k hk
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hk⟩
  let T : Fin n → Nat := fun k => Classical.choose (hT k)
  have hT : ∀ k, k ∈ deps → ∀ t, T k ≤ t → Q k (S.run ψ env X t k) :=
    fun k => Classical.choose_spec (hT k)
  obtain ⟨T', hT'⟩ := fresh_bound ψ i T deps hfresh
  obtain ⟨t1, ht1, hact⟩ := hlive T'
  have hupd : ∀ s, T' ≤ s + 1 → ψ.active (s + 1) i = true → P (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [run_succ]; simp only [ha, ↓reduceIte]
    exact hstep s fun k hk => hT k hk _ (hT' k hk _ hs)
  have key : ∀ d, P (S.run ψ env X (t1 + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, hs⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
      rw [Nat.add_zero, hs]
      exact hupd s (by omega) (hs ▸ hact)
    | succ d ih =>
      rw [← Nat.add_assoc]
      by_cases ha : ψ.active (t1 + d + 1) i = true
      · exact hupd _ (by omega) ha
      · rw [run_succ]; simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact ih
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t1 + d := ⟨t - t1, by omega⟩
  exact key d

/-- Both of two eventually-forever properties hold eventually forever. -/
theorem eventually_and {f : Nat → Prop} {g : Nat → Prop} (hf : ∃ T, ∀ t, T ≤ t → f t)
    (hg : ∃ T, ∀ t, T ≤ t → g t) : ∃ T, ∀ t, T ≤ t → f t ∧ g t := by
  obtain ⟨T1, h1⟩ := hf
  obtain ⟨T2, h2⟩ := hg
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

/-- Finitely many eventually-forever properties hold eventually forever together. -/
theorem eventually_forall_fin {f : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → f i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, f i t := by
  suffices ∀ L : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, f i t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 t (by omega) i hi

end FatTreeTrial
