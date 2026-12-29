import LeanBatfishLib

/-!
# Eventually, under fair schedules

If a router's update gives `Q` whenever the states it reads satisfy `R`, and `R` holds of every
router from some time on, then under a fair schedule `Q` holds of the router from some time on.
-/

namespace Company.Trial

open LeanBatfish.Theory

theorem foldl_max_ge {α : Type} (f : α → Nat) : ∀ (l : List α) (acc : Nat),
    acc ≤ l.foldl (fun a k => max a (f k)) acc ∧ ∀ k ∈ l, f k ≤ l.foldl (fun a k => max a (f k)) acc
  | [], acc => ⟨Nat.le_refl _, by simp⟩
  | k :: l, acc => by
    obtain ⟨h1, h2⟩ := foldl_max_ge f l (max acc (f k))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact Nat.le_trans (Nat.le_max_right _ _) h1
    · exact h2 k' hk'

/-- A bound for finitely many monotone eventualities. -/
theorem fin_bound {n : Nat} (P : Fin n → Nat → Prop) (hmono : ∀ k t t', t ≤ t' → P k t → P k t')
    (h : ∀ k, ∃ t, P k t) : ∃ t, ∀ k, P k t := by
  let f : Fin n → Nat := fun k => Classical.choose (h k)
  refine ⟨(List.finRange n).foldl (fun a k => max a (f k)) 0, fun k => ?_⟩
  exact hmono k _ _ ((foldl_max_ge f _ 0).2 k (List.mem_finRange k)) (Classical.choose_spec (h k))

theorem eventually_update {n : Nat} (S : System n) (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env)
    (X0 : S.States) (i : Fin n) (Q : S.State → Prop) (R : Fin n → S.State → Prop)
    (hR : ∃ T0, ∀ s, T0 ≤ s → ∀ k, R k (S.run ψ env X0 s k))
    (hupd : ∀ (Y : S.States) (s : Nat), (∀ k, R k (Y k)) → Q (S.update i Y (env s i))) :
    ∃ T, ∀ s, T ≤ s → Q (S.run ψ env X0 s i) := by
  obtain ⟨T0, hT0⟩ := hR
  obtain ⟨T1, hT1⟩ := fin_bound (fun k t => ∀ s, t ≤ s → T0 ≤ ψ.dataTime s i k)
    (fun k t t' htt' h s hs => h s (Nat.le_trans htt' hs)) (fun k => hψ.2 i k T0)
  obtain ⟨u, hu, hact⟩ := hψ.1 i T1
  have step : ∀ s, T1 ≤ s + 1 → ψ.active (s + 1) i = true → Q (S.run ψ env X0 (s + 1) i) := by
    intro s hs ha
    rw [System.run]
    simp only [ha, ite_true]
    exact hupd _ _ fun k => hT0 _ (hT1 k _ hs) k
  have key : ∀ d, Q (S.run ψ env X0 (u + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
      exact step u' (by omega) hact
    | succ d ih =>
      by_cases ha : ψ.active (u + d + 1) i = true
      · exact step (u + d) (by omega) ha
      · show Q (S.run ψ env X0 (u + d + 1) i)
        rw [System.run]
        simp only [ha, Bool.false_eq_true, ite_false]
        exact ih
  refine ⟨u, fun s hs => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = u + d := ⟨s - u, by omega⟩
  exact key d

end Company.Trial
