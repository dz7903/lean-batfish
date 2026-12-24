import LeanBatfishLib

/-!
# Eventually-forever properties of single routers under fair schedules
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Theory

theorem bound_fin {n : Nat} (f : Fin n → Nat) : ∃ M, ∀ k, f k ≤ M := by
  refine ⟨(List.finRange n).foldr (fun k m => max (f k) m) 0, fun k => ?_⟩
  have : ∀ l : List (Fin n), k ∈ l → f k ≤ l.foldr (fun k m => max (f k) m) 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a as ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hl with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)
  exact this _ (List.mem_finRange k)

variable {n : Nat} (S : System n)

/-- If every router `k` eventually always satisfies `Q k`, and an update of router `i` from
states satisfying `Q` gives a state satisfying `Qi`, then `i` eventually always satisfies
`Qi`. -/
theorem evf_step (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : Fin n → S.State → Prop) (Qi : S.State → Prop)
    (hQ : ∀ k, ∃ T, ∀ t, T ≤ t → Q k (S.run ψ env X t k))
    (hstep : ∀ (Y : S.States) t, (∀ k, Q k (Y k)) → Qi (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → Qi (S.run ψ env X t i) := by
  have hQ' : ∀ k, ∃ T, ∀ s, T ≤ s → Q k (S.run ψ env X s k) := hQ
  have hT : ∀ k, ∃ D, ∀ s, D ≤ s → ∃ T, (∀ u, T ≤ u → Q k (S.run ψ env X u k)) ∧
      T ≤ ψ.dataTime s i k := by
    intro k
    obtain ⟨T, hT⟩ := hQ' k
    obtain ⟨D, hD⟩ := hψ.2 i k T
    exact ⟨D, fun s hs => ⟨T, hT, hD s hs⟩⟩
  have hT' : ∀ k, ∃ D, ∀ s, D ≤ s → Q k (S.run ψ env X (ψ.dataTime s i k) k) := by
    intro k
    obtain ⟨D, hD⟩ := hT k
    refine ⟨D, fun s hs => ?_⟩
    obtain ⟨T, hT, hle⟩ := hD s hs
    exact hT _ hle
  have hD : ∃ D : Fin n → Nat, ∀ k s, D k ≤ s → Q k (S.run ψ env X (ψ.dataTime s i k) k) :=
    ⟨fun k => Classical.choose (hT' k), fun k => Classical.choose_spec (hT' k)⟩
  obtain ⟨D, hD⟩ := hD
  obtain ⟨M, hM⟩ := bound_fin D
  obtain ⟨t1, ht1, hact⟩ := hψ.1 i M
  -- An active update at time `s + 1 > M` gives `Qi`.
  have hup : ∀ s, M < s + 1 → ψ.active (s + 1) i = true → Qi (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [System.run]
    simp only [ha, if_true]
    exact hstep _ _ fun k => hD k (s + 1) (by have := hM k; omega)
  have hall : ∀ d, Qi (S.run ψ env X (t1 + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, hs⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
      rw [Nat.add_zero, hs]
      exact hup s (by omega) (hs ▸ hact)
    | succ d ih =>
      rw [← Nat.add_assoc]
      by_cases ha : ψ.active (t1 + d + 1) i = true
      · exact hup _ (by omega) ha
      · rw [System.run]
        simp only [ha]
        exact ih
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t1 + d := ⟨t - t1, by omega⟩
  exact hall d

end FatTree.Guarded.K12.Proof
