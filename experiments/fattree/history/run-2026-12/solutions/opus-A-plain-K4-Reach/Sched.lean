import LeanBatfishLib

/-!
# Generic facts about runs under fair schedules
-/

namespace FatTreeTrial

open LeanBatfish.Theory

/-- Finitely many "eventually forever" facts hold together eventually forever. -/
theorem exists_forall_fin {n : Nat} {P : Fin n → Nat → Prop}
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) : ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ i hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- A property that every update of router `i` after `T0` establishes holds eventually
forever, when `i` updates infinitely often. -/
theorem eventually_of_active (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (P : S.State → Prop) (hlive : ψ.Live i) (T0 : Nat)
    (h : ∀ t, T0 ≤ t → ψ.active (t + 1) i = true →
      P (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨t1, ht1, ha1⟩ := hlive T0
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    split
    · exact h t (by omega) ‹_›
    · rcases Nat.lt_or_ge t t1 with hlt | hge
      · have : t + 1 = t1 := by omega
        subst this; rename_i hna; exact absurd ha1 hna
      · exact ih hge

/-- Eventually, every update reads states at least as recent as `T`. -/
theorem reads_recent (ψ : Schedule n) (hf : ψ.Fair) (i : Fin n) (T : Nat) :
    ∃ T', ∀ s, T' ≤ s → ∀ k, T ≤ ψ.dataTime s i k := by
  exact exists_forall_fin (P := fun k s => T ≤ ψ.dataTime s i k) fun k => hf.2 i k T

end FatTreeTrial
