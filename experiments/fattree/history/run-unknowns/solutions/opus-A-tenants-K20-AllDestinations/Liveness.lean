import LeanBatfishLib

/-!
# Eventually forever, one router at a time

Under a fair schedule, if a router's update gives a state satisfying `Gi` whenever the routers
`K` it reads satisfy `G`, and each of them satisfies `G` from some time on, then the router
satisfies `Gi` from some time on.
-/

namespace FatTree.Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

theorem fresh_list (ψ : Schedule n) (hψ : ψ.Fair) (i : Fin n) (K : List (Fin n))
    (T : Fin n → Nat) : ∃ t', ∀ s, t' ≤ s → ∀ k ∈ K, T k ≤ ψ.dataTime s i k := by
  induction K with
  | nil => exact ⟨0, by simp⟩
  | cons k K ih =>
    obtain ⟨t1, h1⟩ := ih
    obtain ⟨t2, h2⟩ := hψ.2 i k (T k)
    refine ⟨max t1 t2, fun s hs k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact h2 s (by omega)
    · exact h1 s (by omega) k' hk'

theorem eventually_update (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (K : List (Fin n)) (G : Fin n → S.State → Prop)
    (hK : ∀ k ∈ K, ∃ T, ∀ t, T ≤ t → G k (S.run ψ env X t k))
    (Gi : S.State → Prop)
    (hstep : ∀ t, (∀ k ∈ K, G k (S.run ψ env X (ψ.dataTime t i k) k)) →
      Gi (S.update i (fun k => S.run ψ env X (ψ.dataTime t i k) k) (env t i))) :
    ∃ T', ∀ t, T' ≤ t → Gi (S.run ψ env X t i) := by
  classical
  let T : Fin n → Nat := fun k => if h : k ∈ K then Classical.choose (hK k h) else 0
  have hT : ∀ k ∈ K, ∀ t, T k ≤ t → G k (S.run ψ env X t k) := by
    intro k hk t ht
    have := Classical.choose_spec (hK k hk)
    simp only [T, hk, dite_true] at ht
    exact this t ht
  obtain ⟨t', ht'⟩ := fresh_list ψ hψ i K T
  obtain ⟨ta, hta, hact⟩ := hψ.1 i t'
  have hgood : ∀ s, t' < s → ψ.active s i = true → Gi (S.run ψ env X s i) := by
    intro s hs ha
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run_succ, if_pos ha]
    exact hstep _ fun k hk => hT k hk _ (ht' _ (by omega) k hk)
  refine ⟨ta, fun t htt => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hat : ψ.active (t + 1) i = true
    · exact hgood _ (by omega) hat
    · rcases Nat.lt_or_ge t ta with hlt | hge
      · have : ta = t + 1 := by omega
        subst this; exact absurd hact hat
      · rw [run_succ, if_neg hat]
        exact ih hge

/-- Finitely many eventual properties hold together eventually. -/
theorem eventually_all (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  suffices ∀ L : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, P i t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons k L ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h k
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 t (by omega) i hi

end FatTree.Trial
