import LeanBatfish.Theory.Dynamics

/-!
# Eventually stable properties of one router

Under a fair schedule, a router whose update establishes `Q` as soon as the routers it depends
on satisfy theirs (and all routers satisfy an invariant) satisfies `Q` from some time on, once
the routers it depends on do.
-/

namespace FatTree.Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- A bound on finitely many times. -/
theorem bound_list {α : Type} (l : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ l, ∃ T, ∀ t, T ≤ t → P a t) : ∃ T, ∀ a ∈ l, ∀ t, T ≤ t → P a t := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨T1, h1⟩ := h a (by simp)
    obtain ⟨T2, h2⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max T1 T2, fun b hb t ht => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 t (by omega)
    · exact h2 b hb t (by omega)

theorem eventually_dep (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X0 : S.States)
    (Inv : Fin n → S.State → Prop) (hInv : ∀ t k, Inv k (S.run ψ env X0 t k))
    (R Q : Fin n → S.State → Prop) (i : Fin n) (deps : List (Fin n))
    (hdeps : ∀ j ∈ deps, ∃ T, ∀ t, T ≤ t → R j (S.run ψ env X0 t j))
    (hstep : ∀ t (Y : S.States), (∀ k, Inv k (Y k)) → (∀ j ∈ deps, R j (Y j)) →
      Q i (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → Q i (S.run ψ env X0 t i) := by
  obtain ⟨T0, hT0⟩ := bound_list deps (fun j t => R j (S.run ψ env X0 t j)) hdeps
  obtain ⟨T1, hT1⟩ := bound_list deps (fun j s => T0 ≤ ψ.dataTime s i j)
    (fun j _ => hψ.2 i j T0)
  obtain ⟨t1, ht1, hact⟩ := hψ.1 i T1
  -- An update at time `s + 1 ≥ T1` establishes `Q`.
  have hupd : ∀ s, T1 ≤ s + 1 → ψ.active (s + 1) i = true → Q i (S.run ψ env X0 (s + 1) i) := by
    intro s hs ha
    rw [System.run]
    simp only [ha, if_true]
    exact hstep _ _ (fun k => hInv _ k) fun j hj => hT0 j hj _ (hT1 j hj (s + 1) hs)
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ s ih =>
    by_cases ha : ψ.active (s + 1) i = true
    · exact hupd s (by omega) ha
    · have hs : t1 ≤ s := by
        rcases Nat.lt_or_ge s t1 with h | h
        · have : t1 = s + 1 := by omega
          subst this; exact absurd hact ha
        · exact h
      have := ih hs
      rw [System.run]
      simp only [ha]
      exact this

theorem eventually_and {P Q : Nat → Prop} (hP : ∃ T, ∀ t, T ≤ t → P t)
    (hQ : ∃ T, ∀ t, T ≤ t → Q t) : ∃ T, ∀ t, T ≤ t → P t ∧ Q t := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

end FatTree.Trial
