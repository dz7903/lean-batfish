import LeanBatfishLib

/-! Eventually-forever facts about runs under fair schedules. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Theory

theorem fin_max {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ k, ∃ T, ∀ t, T ≤ t → Q k t) :
    ∃ T, ∀ k, ∀ t, T ≤ t → Q k t := by
  suffices ∀ l : List (Fin n), ∃ T, ∀ k ∈ l, ∀ t, T ≤ t → Q k t by
    obtain ⟨T, hT⟩ := this (List.finRange n)
    exact ⟨T, fun k => hT k (List.mem_finRange k)⟩
  intro l
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨Ta, hTa⟩ := h a
    refine ⟨max T Ta, fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact hTa t (by omega)
    · exact hT k hk t (by omega)

theorem ev_and {A B : Nat → Prop} (ha : ∃ T, ∀ t, T ≤ t → A t) (hb : ∃ T, ∀ t, T ≤ t → B t) :
    ∃ T, ∀ t, T ≤ t → A t ∧ B t := by
  obtain ⟨T1, h1⟩ := ha
  obtain ⟨T2, h2⟩ := hb
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

/-- If, from some time on, every router's state satisfies `P`, and an update of router `i` on
states satisfying `P` gives a state satisfying `Q`, then from some time on router `i`'s state
satisfies `Q`. -/
theorem ev_update {n : Nat} (S : System n) (ψ : Schedule n) (hf : ψ.Fair) (env : S.Env)
    (X0 : S.States) (i : Fin n) (P : Fin n → S.State → Prop) (Q : S.State → Prop)
    (hP : ∃ T, ∀ t, T ≤ t → ∀ k, P k (S.run ψ env X0 t k))
    (hupd : ∀ (Y : S.States) t, (∀ k, P k (Y k)) → Q (S.update i Y (env t i))) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X0 t i) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T1, hT1⟩ := fin_max (fun k s => T ≤ ψ.dataTime s i k) (fun k => hf.2 i k T)
  obtain ⟨ta, hta, hact⟩ := hf.1 i T1
  refine ⟨ta, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [System.run]
    dsimp only
    split
    · exact hupd _ _ fun k => hT _ (hT1 k _ (by omega)) k
    · rename_i hna
      have : ta ≠ t + 1 := by rintro rfl; exact hna hact
      exact ih (by omega)

end FatTree.Plain.K4.Sol
