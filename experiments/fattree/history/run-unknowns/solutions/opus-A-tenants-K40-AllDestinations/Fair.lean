import LeanBatfish

/-!
# Eventually, under fair schedules

A router whose every update, made while what it reads of some routers satisfies given
properties, satisfies `Q` eventually satisfies `Q` forever, as soon as those properties hold
eventually forever of those routers.
-/

namespace Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- Eventually forever, what `i` reads of each router of `K` satisfies its property. -/
theorem reads_eventually (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (P : Fin n → S.State → Prop) :
    ∀ K : List (Fin n), (∀ k ∈ K, ∃ T, ∀ t, T ≤ t → P k (S.run ψ env X t k)) →
      ∃ T, ∀ s, T ≤ s → ∀ k ∈ K, P k (S.run ψ env X (ψ.dataTime s i k) k)
  | [], _ => ⟨0, fun _ _ k hk => by cases hk⟩
  | k :: K, h => by
    obtain ⟨T1, h1⟩ := reads_eventually ψ hψ env X i P K (fun k hk => h k (List.mem_cons_of_mem _ hk))
    obtain ⟨Tk, hk⟩ := h k List.mem_cons_self
    obtain ⟨T2, h2⟩ := hψ.2 i k Tk
    refine ⟨max T1 T2, fun s hs k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact hk _ (h2 s (by omega))
    · exact h1 s (by omega) k' hk'

theorem eventually_of_updates (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (Q : S.State → Prop) (T : Nat)
    (hupd : ∀ t, T ≤ t →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hψ.1 i T
  obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
  refine ⟨s + 1, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = s + 1 + m := ⟨t - (s + 1), by omega⟩
  induction m with
  | zero =>
    rw [Nat.add_zero, run_succ, if_pos hact]
    exact hupd s (by omega)
  | succ m ih =>
    rw [show s + 1 + (m + 1) = (s + 1 + m) + 1 by omega, run_succ]
    split
    · exact hupd _ (by omega)
    · exact ih (by omega)

/-- **Eventually forever, from what a router reads.** -/
theorem eventually_of_reads (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (P : Fin n → S.State → Prop) (K : List (Fin n))
    (hK : ∀ k ∈ K, ∃ T, ∀ t, T ≤ t → P k (S.run ψ env X t k)) (Q : S.State → Prop)
    (hQ : ∀ t, (∀ k ∈ K, P k (S.run ψ env X (ψ.dataTime (t + 1) i k) k)) →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := reads_eventually S ψ hψ env X i P K hK
  exact eventually_of_updates S ψ hψ env X i Q T fun t ht => hQ t (hT (t + 1) (by omega))

end Trial
