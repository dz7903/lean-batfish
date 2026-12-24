import LeanBatfish

/-!
# Runs under a schedule: what holds after every update from some time on holds forever
-/

namespace FatTree.Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

theorem run_active {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

theorem persist (G : S.State → Prop) (i : Fin n) (T : Nat)
    (hupd : ∀ s, T ≤ s → ψ.active (s + 1) i = true → G (S.run ψ env X (s + 1) i))
    (A : Nat) (hTA : T ≤ A) (hA : G (S.run ψ env X A i)) :
    ∀ t, A ≤ t → G (S.run ψ env X t i) := by
  intro t ht
  induction t with
  | zero =>
    have : A = 0 := by omega
    subst this; exact hA
  | succ t ih =>
    rcases Nat.lt_or_ge t A with h | h
    · have : A = t + 1 := by omega
      subst this; exact hA
    · cases hact : ψ.active (t + 1) i
      · rw [run_inactive S ψ env X hact]; exact ih h
      · exact hupd t (by omega) hact

/-- What every update of router `i` after time `T` gives holds from some time on, when `i`
updates infinitely often. -/
theorem eventually_of_updates {i : Fin n} (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (G : S.State → Prop) (T : Nat)
    (hupd : ∀ s, T ≤ s → ψ.active (s + 1) i = true → G (S.run ψ env X (s + 1) i)) :
    ∃ A, ∀ t, A ≤ t → G (S.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T
  obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
  exact ⟨s + 1, persist S ψ env X G i T hupd (s + 1) (by omega) (hupd s (by omega) hact)⟩

/-- A bound for each router gives a bound for all. -/
theorem uniform {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  let f : Fin n → Nat := fun i => Classical.choose (h i)
  have hf : ∀ i t, f i ≤ t → P i t := fun i => Classical.choose_spec (h i)
  have hle : ∀ (l : List (Fin n)) (i : Fin n), i ∈ l → f i ≤ l.foldr (fun j m => max (f j) m) 0 := by
    intro l
    induction l with
    | nil => intro i hi; cases hi
    | cons a as ih =>
      intro i hi
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih i hi) (Nat.le_max_right _ _)
  exact ⟨(List.finRange n).foldr (fun j m => max (f j) m) 0, fun i t ht =>
    hf i t (Nat.le_trans (hle _ i (List.mem_finRange i)) ht)⟩

end FatTree.Trial
