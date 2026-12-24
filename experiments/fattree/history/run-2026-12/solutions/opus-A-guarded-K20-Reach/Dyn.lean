import LeanBatfish

/-!
# Eventually-stable facts under fair schedules

Generic lemmas: a fact that holds of every router from some time on, and a fact that an update
establishes whenever the routers it reads satisfy facts that hold from some time on.
-/

namespace Trial

open LeanBatfish.Theory

/-- From a bound for each router to one bound for all. -/
theorem eventually_all {n : Nat} {R : Fin n → Nat → Prop}
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → R i t) : ∃ T, ∀ t, T ≤ t → ∀ i, R i t := by
  have hc := fun i => Classical.choose_spec (h i)
  let T : Fin n → Nat := fun i => Classical.choose (h i)
  let M : List (Fin n) → Nat := fun l => l.foldr (fun i m => max (T i) m) 0
  have hM : ∀ l : List (Fin n), ∀ i ∈ l, T i ≤ M l := by
    intro l
    induction l with
    | nil => intro i hi; cases hi
    | cons a as ih =>
      intro i hi
      simp only [M, List.foldr_cons] at *
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih i hi) (Nat.le_max_right _ _)
  refine ⟨M (List.finRange n), fun t ht i => hc i t ?_⟩
  exact Nat.le_trans (hM _ i (List.mem_finRange i)) ht

variable {n : Nat} (S : System n)

/-- If the facts `P` hold of all routers from some time on, and an update of router `i` on
states satisfying `P` gives a state satisfying `Q`, then `Q` holds of router `i` from some time
on, under a fair schedule. -/
theorem eventually_update {ψ : Schedule n} (hψ : ψ.Fair) {env : S.Env} {X : S.States}
    {Adm : Fin n → S.Input → Prop} (henv : ∀ t i, Adm i (env t i))
    (P : Fin n → S.State → Prop) (Q : S.State → Prop) (i : Fin n)
    (hP : ∃ T, ∀ t, T ≤ t → ∀ k, P k (S.run ψ env X t k))
    (hQ : ∀ (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → Q (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T1, hT1⟩ := eventually_all (R := fun k s => T ≤ ψ.dataTime s i k)
    (fun k => hψ.2 i k T)
  obtain ⟨t', ht', hact⟩ := hψ.1 i T1
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [hs, System.run]
    dsimp only
    rw [← hs, if_pos hact]
    exact hQ _ _ (henv _ _) fun k => hT _ (hT1 t' (by omega) k) k
  | succ d ih =>
    rw [show t' + (d + 1) = (t' + d) + 1 by omega, System.run]
    dsimp only
    split
    · exact hQ _ _ (henv _ _) fun k => hT _ (hT1 _ (by omega) k) k
    · exact ih (by omega)

/-- `eventually_update` for all routers at once. -/
theorem eventually_update_all {ψ : Schedule n} (hψ : ψ.Fair) {env : S.Env} {X : S.States}
    {Adm : Fin n → S.Input → Prop} (henv : ∀ t i, Adm i (env t i))
    (P : Fin n → S.State → Prop) (Q : Fin n → S.State → Prop)
    (hP : ∃ T, ∀ t, T ≤ t → ∀ k, P k (S.run ψ env X t k))
    (hQ : ∀ i (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → Q i (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i (S.run ψ env X t i) :=
  eventually_all fun i => eventually_update S hψ henv P (Q i) i hP (hQ i)

end Trial
