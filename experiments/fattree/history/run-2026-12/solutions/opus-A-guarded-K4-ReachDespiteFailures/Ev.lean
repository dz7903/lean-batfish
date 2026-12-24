import LeanBatfish.Theory.Dynamics

/-! A generic liveness lemma for runs of a routing system. -/

namespace FatTree.Guarded.K4.Sol

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

theorem fresh_bound {ψ : Schedule n} {env : S.Env} {X : S.States} (i : Fin n)
    (K : List (Fin n)) (hfresh : ∀ k ∈ K, ψ.Fresh i k)
    (Q : Fin n → S.State → Prop) (hK : ∀ k ∈ K, ∃ T, ∀ t, T ≤ t → Q k (S.run ψ env X t k)) :
    ∃ T0, ∀ k ∈ K, ∀ s, T0 ≤ s → Q k (S.run ψ env X (ψ.dataTime s i k) k) := by
  induction K with
  | nil => exact ⟨0, fun k hk => by cases hk⟩
  | cons k K ih =>
    obtain ⟨T1, h1⟩ := ih (fun k hk => hfresh k (List.mem_cons_of_mem _ hk))
      (fun k hk => hK k (List.mem_cons_of_mem _ hk))
    obtain ⟨Tk, hk⟩ := hK k (List.mem_cons_self ..)
    obtain ⟨t', ht'⟩ := hfresh k (List.mem_cons_self ..) Tk
    refine ⟨max T1 t', fun k' hk' s hs => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hk _ (ht' s (by omega))
    · exact h1 k' hk' s (by omega)

theorem ev_update {ψ : Schedule n} {env : S.Env} {X : S.States} (i : Fin n)
    (hlive : ψ.Live i) (K : List (Fin n)) (hfresh : ∀ k ∈ K, ψ.Fresh i k)
    (Q : Fin n → S.State → Prop) (hK : ∀ k ∈ K, ∃ T, ∀ t, T ≤ t → Q k (S.run ψ env X t k))
    (Inv : Fin n → S.State → Prop) (hinv : ∀ t k, Inv k (S.run ψ env X t k))
    (P : S.State → Prop)
    (hstep : ∀ t (Y : S.States), (∀ k, Inv k (Y k)) → (∀ k ∈ K, Q k (Y k)) →
      P (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨T0, hT0⟩ := fresh_bound S i K hfresh Q hK
  obtain ⟨t1, ht1, hact⟩ := hlive T0
  have hupd : ∀ s, T0 ≤ s + 1 → ψ.active (s + 1) i = true → P (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [run_succ, if_pos ha]
    exact hstep _ _ (fun k => hinv _ k) (fun k hk => hT0 k hk _ hs)
  suffices h : ∀ d, P (S.run ψ env X (t1 + d) i) from
    ⟨t1, fun t ht => by obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht; exact h d⟩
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
    · rw [run_succ, if_neg ha]; exact ih

end FatTree.Guarded.K4.Sol
