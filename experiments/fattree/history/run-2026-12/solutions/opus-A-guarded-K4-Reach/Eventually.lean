import LeanBatfish

/-!
# Eventually-forever properties of runs under fair schedules

If every router `k` eventually satisfies `R k` forever, and an update of router `i` from states
satisfying an invariant and `R` gives a state satisfying `Q`, then `i` eventually satisfies `Q`
forever.
-/

namespace LeanBatfish.Theory

theorem uniform_eventually {n : Nat} (P : Fin n → Nat → Prop)
    (h : ∀ k, ∃ T, ∀ t, T ≤ t → P k t) : ∃ T, ∀ k t, T ≤ t → P k t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ k ∈ l, ∀ t, T ≤ t → P k t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun k hk => by cases hk⟩
    | cons a l ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨Ta, hTa⟩ := h a
      refine ⟨max T Ta, fun k hk t ht => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hTa t (by omega)
      · exact hT k hk t (by omega)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun k t ht => hT k (List.mem_finRange k) t ht⟩

namespace System

variable {n : Nat} (S : System n)

theorem run_active (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n)
    (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [run]; simp [h]

theorem run_inactive (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n)
    (h : ψ.active (t + 1) i = false) : S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [run]; simp [h]

theorem eventually_of_update (Adm : Fin n → S.Input → Prop) (ψ : Schedule n) (hfair : ψ.Fair)
    (env : S.Env) (henv : ∀ t i, Adm i (env t i)) (X : S.States)
    (Inv : Fin n → S.State → Prop) (hinv : ∀ t k, Inv k (S.run ψ env X t k))
    (R : Fin n → S.State → Prop) (hR : ∀ k, ∃ T, ∀ t, T ≤ t → R k (S.run ψ env X t k))
    (Q : S.State → Prop) (i : Fin n)
    (hupd : ∀ (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ k, R k (Y k)) →
      Q (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := uniform_eventually _ hR
  obtain ⟨t', ht'⟩ := uniform_eventually (fun k s => T ≤ ψ.dataTime s i k)
    (fun k => hfair.2 i k T)
  obtain ⟨t1, ht1, hact⟩ := hfair.1 i t'
  have key : ∀ s, t' ≤ s + 1 → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [run_active S ψ env X s i ha]
    exact hupd _ _ (henv _ _) (fun k => hinv _ k)
      (fun k => hT k _ (ht' k (s + 1) hs))
  have hd : ∀ d, Q (S.run ψ env X (t1 + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, hs⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
      rw [Nat.add_zero, hs]
      exact key s (by omega) (hs ▸ hact)
    | succ d ih =>
      rw [← Nat.add_assoc]
      cases ha : ψ.active (t1 + d + 1) i with
      | true => exact key _ (by omega) ha
      | false => rw [run_inactive S ψ env X _ i ha]; exact ih
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t1 + d := ⟨t - t1, by omega⟩
  exact hd d

theorem eventually_and {P Q : Nat → Prop} (hP : ∃ T, ∀ t, T ≤ t → P t)
    (hQ : ∃ T, ∀ t, T ≤ t → Q t) : ∃ T, ∀ t, T ≤ t → P t ∧ Q t := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  exact ⟨max a b, fun t ht => ⟨ha t (by omega), hb t (by omega)⟩⟩

end System

end LeanBatfish.Theory
