import experiments.fattree.runs.trial.Live

/-!
# Runs

Under a fair schedule, the cores, then the aggregation routers, then the edge routers end up
holding a route for the prefix, and the invariant holds at all times.
-/

namespace FT

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem foldr_max_ge {α : Type} (f : α → Nat) : ∀ (l : List α) (a : α), a ∈ l →
    f a ≤ l.foldr (fun j acc => max (f j) acc) 0 := by
  intro l
  induction l with
  | nil => intro a h; cases h
  | cons b bs ih =>
    intro a h
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih a h) (Nat.le_max_right _ _)

theorem bound_all {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ i t, T ≤ t → Q i t := by
  refine ⟨(List.finRange n).foldr (fun i acc => max (Classical.choose (h i)) acc) 0, ?_⟩
  intro i t ht
  apply Classical.choose_spec (h i)
  exact Nat.le_trans (foldr_max_ge (fun i => Classical.choose (h i)) _ i (List.mem_finRange i)) ht

/-- Eventually all reads are at least as recent as `T`. -/
theorem fresh_after {n : Nat} (ψ : Schedule n) (hf : ψ.Fair) (T : Nat) :
    ∃ T', T ≤ T' ∧ ∀ s, T' ≤ s → ∀ i k, T ≤ ψ.dataTime s i k := by
  obtain ⟨T1, h1⟩ := bound_all (fun (i : Fin n) s => ∀ k, T ≤ ψ.dataTime s i k) (fun i => by
    obtain ⟨T2, h2⟩ := bound_all (fun (k : Fin n) s => T ≤ ψ.dataTime s i k)
      (fun k => (hf.2 i k T).imp fun t' h s hs => h s hs)
    exact ⟨T2, fun t ht k => h2 k t ht⟩)
  exact ⟨max T T1, Nat.le_max_left _ _, fun s hs i k => h1 i s (by omega) k⟩

section
variable (S : System n)

/-- If every update after `T0` gives a state with `P`, then after the first one, `P` holds. -/
theorem after_update (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop)
    (T0 : Nat) (hupd : ∀ s, T0 < s → ψ.active s i = true → P (S.run ψ env X s i))
    (s0 : Nat) (hs0 : T0 < s0) (ha0 : ψ.active s0 i = true) :
    ∀ t, s0 ≤ t → P (S.run ψ env X t i) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hact : ψ.active (t + 1) i = true
    · exact hupd (t + 1) (by omega) hact
    · have : S.run ψ env X (t + 1) i = S.run ψ env X t i := by
        rw [System.run]; simp [hact]
      rw [this]
      by_cases h : s0 = t + 1
      · subst h; exact absurd ha0 hact
      · exact ih (by omega)

theorem run_succ_active (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (s : Nat)
    (ha : ψ.active (s + 1) i = true) :
    S.run ψ env X (s + 1) i = S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  rw [System.run]; simp [ha]

end

end FT
