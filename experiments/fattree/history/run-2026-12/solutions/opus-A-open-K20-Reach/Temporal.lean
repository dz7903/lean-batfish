import LeanBatfish

/-! Eventually-forever facts about runs under fair schedules. -/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

/-- Router `i`'s state satisfies `P` from some time on. -/
def EF (i : Fin n) (P : S.State → Prop) : Prop := ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i)

variable {S ψ env X}

theorem reads_EF (hfair : ψ.Fair) {k : Fin n} {P : S.State → Prop} (h : EF S ψ env X k P)
    (i : Fin n) : ∃ T, ∀ s, T ≤ s → P (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨T', hT'⟩ := hfair.2 i k T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

theorem run_active {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

theorem stable_EF (hfair : ψ.Fair) {i : Fin n} {P : S.State → Prop}
    (h : ∃ T0, ∀ t, T0 ≤ t → ψ.active (t + 1) i = true →
      P (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    EF S ψ env X i P := by
  obtain ⟨T0, hT0⟩ := h
  obtain ⟨t', ht', hact⟩ := hfair.1 i T0
  have key : ∀ d, P (S.run ψ env X (t' + d) i) := by
    intro d
    induction d with
    | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [run_active hact]; exact hT0 s (by omega) hact
    | succ d ih =>
      rw [← Nat.add_assoc]
      cases hA : ψ.active (t' + d + 1) i
      · rw [run_inactive hA]; exact ih
      · rw [run_active hA]; exact hT0 _ (by omega) hA
  refine ⟨t', fun t ht => ?_⟩
  have := key (t - t')
  rwa [Nat.add_sub_cancel' ht] at this

theorem foldr_max_le {α : Type} (f : α → Nat) :
    ∀ (l : List α), ∀ a ∈ l, f a ≤ l.foldr (fun b m => max (f b) m) 0
  | [], a, ha => by cases ha
  | b :: l, a, ha => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (foldr_max_le f l a ha) (Nat.le_max_right _ _)

theorem combine {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  let Tf := fun i => Classical.choose (h i)
  refine ⟨(List.finRange n).foldr (fun b m => max (Tf b) m) 0, fun t ht i => ?_⟩
  exact Classical.choose_spec (h i) t
    (Nat.le_trans (foldr_max_le Tf _ i (List.mem_finRange i)) ht)

end FatTree.Open.K20.Trial
