import experiments.fattree.runs.trial.Live

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section Generic

variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

theorem run_succ (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- If every update of `i` from some time on gives a state satisfying `R`, then from some
time on `i`'s state satisfies `R`. -/
theorem eventually_update {i : Fin n} (hlive : ψ.Live i) {R : S.State → Prop} {C : Nat → Prop}
    (hC : ∃ T, ∀ s, T ≤ s → C s)
    (hR : ∀ s, C s → R (S.update i (fun k => S.run ψ env X (ψ.dataTime s i k) k) (env s i))) :
    ∃ T, ∀ t, T ≤ t → R (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := hC
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    split
    · exact hR _ (hT _ (by omega))
    · rename_i hna
      have : t1 ≠ t + 1 := by intro h; subst h; rw [hact] at hna; exact hna rfl
      exact ih (by omega)

/-- What a router reads of a fresh neighbor eventually satisfies what the neighbor eventually
satisfies forever. -/
theorem eventually_read {i k : Fin n} (hfresh : ψ.Fresh i k) {Q : S.State → Prop}
    (hQ : ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t k)) :
    ∃ T, ∀ s, T ≤ s → Q (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hQ
  obtain ⟨T', hT'⟩ := hfresh T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

theorem eventually_and {A B : Nat → Prop} (ha : ∃ T, ∀ s, T ≤ s → A s)
    (hb : ∃ T, ∀ s, T ≤ s → B s) : ∃ T, ∀ s, T ≤ s → A s ∧ B s := by
  obtain ⟨T1, h1⟩ := ha
  obtain ⟨T2, h2⟩ := hb
  exact ⟨max T1 T2, fun s hs => ⟨h1 s (by omega), h2 s (by omega)⟩⟩

theorem eventually_all {Q : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

end Generic

/-- Pigeonhole: a list of at most `n` numbers misses one of `0, ..., n`. -/
theorem exists_not_mem : ∀ (n : Nat) (J : List Nat), J.length ≤ n → ∃ j ≤ n, j ∉ J
  | 0, J, h => ⟨0, Nat.le_refl _, by intro hj; cases J with
      | nil => cases hj
      | cons _ _ => simp at h⟩
  | n + 1, J, h => by
    by_cases hm : n + 1 ∈ J
    · obtain ⟨j, hj, hjn⟩ := exists_not_mem n (J.erase (n + 1))
        (by rw [List.length_erase_of_mem hm]; omega)
      refine ⟨j, by omega, fun hjJ => hjn ?_⟩
      exact (List.mem_erase_of_ne (by omega)).mpr hjJ
    · exact ⟨n + 1, Nat.le_refl _, hm⟩

end FatTreeProof
