import LeanBatfish

/-! Generic facts about runs under fair schedules. -/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

theorem run_succ (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- If every update of `i` after time `T` gives a state satisfying `Q`, and `i` keeps
updating, then `Q` holds of `i` from some time on. -/
theorem eventually_of_updates {i : Fin n} {Q : S.State → Prop} {T : Nat}
    (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (h : ∀ s, T < s → ψ.active s i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime s i k) k) (env s i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T
  refine ⟨t', fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    split
    · exact h _ (by omega) ‹_›
    · rcases Nat.lt_or_ge t t' with hlt | hge
      · rename_i hna
        have : t + 1 = t' := by omega
        subst this; simp_all
      · exact ih hge

/-- What `i` reads of `k` eventually satisfies what `k` eventually always satisfies. -/
theorem eventually_reads {i k : Fin n} {Q : S.State → Prop}
    (hfresh : ∀ t, ∃ t', ∀ s, t' ≤ s → t ≤ ψ.dataTime s i k)
    (hk : ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t k)) :
    ∃ T, ∀ s, T ≤ s → Q (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hk
  obtain ⟨t', ht'⟩ := hfresh T
  exact ⟨t', fun s hs => hT _ (ht' s hs)⟩

/-- Eventually-always properties of finitely many routers hold together eventually. -/
theorem eventually_all {P : Fin n → Nat → Prop}
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) : ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩
  intro l
  induction l with
  | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := h a
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h2 t (by omega)
    · exact h1 t (by omega) i hi

end FatTree.Guarded.K12.Proof
