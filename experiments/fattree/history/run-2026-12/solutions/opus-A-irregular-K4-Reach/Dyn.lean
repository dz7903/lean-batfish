import LeanBatfish

/-!
# Generic facts about runs used for eventual stability
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- A property that every activation after `t₀` establishes holds from the first such
activation on. -/
theorem stick (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (Q : S.State → Prop)
    (t₀ : Nat) (h : ∀ s, t₀ ≤ s → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i))
    (t₁ : Nat) (h₁ : t₀ < t₁) (ha : ψ.active t₁ i = true) :
    ∀ t, t₁ ≤ t → Q (S.run ψ env X t i) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hact : ψ.active (t + 1) i = true
    · exact h t (by omega) hact
    · rcases Nat.lt_or_ge t t₁ with hlt | hge
      · have : t₁ = t + 1 := by omega
        subst this; exact absurd ha hact
      · rw [run_succ]; simp only [hact]; exact ih hge

/-- If every update of router `i` reading states that satisfy `R` gives a state satisfying `Q`,
and eventually all reads of `i` satisfy `R`, then eventually `i` satisfies `Q` forever. -/
theorem eventually_of_step (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (Q : S.State → Prop) (R : Fin n → S.State → Prop)
    (hR : ∀ k, ∃ T, ∀ t, T ≤ t → R k (S.run ψ env X t k))
    (hstep : ∀ t (Y : S.States), (∀ k, R k (Y k)) → Q (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i) := by
  -- a time after which every read satisfies `R`
  have hread : ∀ k, ∃ T, ∀ s, T ≤ s → R k (S.run ψ env X (ψ.dataTime s i k) k) := by
    intro k
    obtain ⟨T, hT⟩ := hR k
    obtain ⟨t', ht'⟩ := hψ.2 i k T
    exact ⟨t', fun s hs => hT _ (ht' s hs)⟩
  have hall : ∀ m, m ≤ n → ∃ T, ∀ k : Fin n, k.val < m → ∀ s, T ≤ s →
      R k (S.run ψ env X (ψ.dataTime s i k) k) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨T, hT⟩ := ih (by omega)
      obtain ⟨T', hT'⟩ := hread ⟨m, by omega⟩
      refine ⟨max T T', fun k hk s hs => ?_⟩
      rcases Nat.lt_or_ge k.val m with h | h
      · exact hT k h s (by omega)
      · obtain ⟨kv, hkv⟩ := k; have : kv = m := (by simp only [Fin.val_mk] at h hk; omega)
        subst this; exact hT' s (by omega)
  obtain ⟨T, hT⟩ := hall n (Nat.le_refl _)
  obtain ⟨t₁, ht₁, ha⟩ := hψ.1 i T
  refine ⟨t₁, stick S ψ env X i Q T (fun s hs hact => ?_) t₁ ht₁ ha⟩
  rw [run_succ]; simp only [hact, ite_true]
  exact hstep _ _ fun k => hT k k.isLt _ (by omega)

/-- Eventually-forever properties of finitely many routers hold together eventually. -/
theorem eventually_all (P : Fin n → Nat → Prop) (hf : ∀ k : Fin n, ∃ T, ∀ t, T ≤ t → P k t) :
    ∃ T, ∀ t, T ≤ t → ∀ k : Fin n, P k t := by
  have : ∀ m, m ≤ n → ∃ T, ∀ t, T ≤ t → ∀ k : Fin n, k.val < m → P k t := by
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨T, hT⟩ := ih (by omega)
      obtain ⟨T', hT'⟩ := hf ⟨m, by omega⟩
      refine ⟨max T T', fun t ht k hk => ?_⟩
      rcases Nat.lt_or_ge k.val m with h | h
      · exact hT t (by omega) k h
      · obtain ⟨kv, hkv⟩ := k; have : kv = m := (by simp only [Fin.val_mk] at h hk; omega)
        subst this; exact hT' t (by omega)
  obtain ⟨T, hT⟩ := this n (Nat.le_refl _)
  exact ⟨T, fun t ht k => hT t ht k k.isLt⟩

end FatTree.Irregular.K4.Proof
