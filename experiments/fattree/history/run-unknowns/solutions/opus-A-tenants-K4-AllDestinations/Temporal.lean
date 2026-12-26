import LeanBatfish.Theory.Dynamics

/-!
# Eventually stable facts from updates

If an update of router `i` produces a state satisfying `Q` whenever the states it reads
satisfy `P`, and each `P k` holds of router `k` from some time on, then `Q` holds of router
`i` from some time on, under a fair schedule.
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

/-- A bound for finitely many eventually-true facts. -/
theorem uniform_list {α : Type} (R : α → Nat → Prop) (hmono : ∀ a T T', T ≤ T' → R a T → R a T') :
    ∀ l : List α, (∀ a ∈ l, ∃ T, R a T) → ∃ T, ∀ a ∈ l, R a T := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, by simp⟩
  | cons a as ih =>
    intro h
    obtain ⟨T1, h1⟩ := h a (by simp)
    obtain ⟨T2, h2⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨max T1 T2, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hmono _ _ _ (Nat.le_max_left _ _) h1
    · exact hmono _ _ _ (Nat.le_max_right _ _) (h2 b hb)

theorem uniform_fin (R : Fin n → Nat → Prop) (hmono : ∀ a T T', T ≤ T' → R a T → R a T')
    (h : ∀ a, ∃ T, R a T) : ∃ T, ∀ a, R a T := by
  obtain ⟨T, hT⟩ := uniform_list R hmono (List.finRange n) (fun a _ => h a)
  exact ⟨T, fun a => hT a (List.mem_finRange a)⟩

/-- Eventually forever. -/
def EvAlways (P : Nat → Prop) : Prop := ∃ T, ∀ t, T ≤ t → P t

theorem EvAlways.and {P Q : Nat → Prop} (hP : EvAlways P) (hQ : EvAlways Q) :
    EvAlways fun t => P t ∧ Q t := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

theorem EvAlways.mono {P Q : Nat → Prop} (hP : EvAlways P) (h : ∀ t, P t → Q t) :
    EvAlways Q := by
  obtain ⟨T, hT⟩ := hP
  exact ⟨T, fun t ht => h t (hT t ht)⟩

theorem EvAlways.of_always {P : Nat → Prop} (h : ∀ t, P t) : EvAlways P := ⟨0, fun t _ => h t⟩

theorem EvAlways.fin (P : Fin n → Nat → Prop) (h : ∀ k, EvAlways (P k)) :
    EvAlways fun t => ∀ k, P k t := by
  obtain ⟨T, hT⟩ := uniform_fin (fun k T => ∀ t, T ≤ t → P k t)
    (fun _ T T' hle h t ht => h t (by omega)) h
  exact ⟨T, fun t ht k => hT k t ht⟩

/-- **The update lemma.** -/
theorem evAlways_update (Adm : Fin n → S.Input → Prop) (ψ : Schedule n) (hψ : ψ.Fair)
    (env : S.Env) (henv : ∀ t i, Adm i (env t i)) (X0 : S.States) (i : Fin n)
    (P : Fin n → S.State → Prop) (Q : S.State → Prop)
    (hP : ∀ k, EvAlways fun t => P k (S.run ψ env X0 t k))
    (hQ : ∀ Y x, Adm i x → (∀ k, P k (Y k)) → Q (S.update i Y x)) :
    EvAlways fun t => Q (S.run ψ env X0 t i) := by
  obtain ⟨T0, hT0⟩ := EvAlways.fin _ hP
  -- From some time on, router `i` reads states from time `T0` on.
  obtain ⟨t1, ht1⟩ := uniform_fin (fun k t1 => ∀ s, t1 ≤ s → T0 ≤ ψ.dataTime s i k)
    (fun _ T T' hle h s hs => h s (by omega)) (fun k => hψ.2 i k T0)
  obtain ⟨t2, ht2, hact⟩ := hψ.1 i t1
  have hupd : ∀ s, t1 ≤ s + 1 → ψ.active (s + 1) i = true →
      Q (S.run ψ env X0 (s + 1) i) := by
    intro s hs ha
    rw [run]
    simp only [ha, ↓reduceIte]
    exact hQ _ _ (henv _ _) fun k => hT0 _ (ht1 k (s + 1) hs) k
  suffices h : ∀ k, Q (S.run ψ env X0 (t2 + k) i) by
    refine ⟨t2, fun t ht => ?_⟩
    have := h (t - t2)
    rwa [show t2 + (t - t2) = t by omega] at this
  intro k
  induction k with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t2 = s + 1 := ⟨t2 - 1, by omega⟩
    rw [Nat.add_zero, hs]
    exact hupd s (by omega) (hs ▸ hact)
  | succ k ih =>
    rw [← Nat.add_assoc]
    by_cases ha : ψ.active (t2 + k + 1) i = true
    · exact hupd _ (by omega) ha
    · rw [run]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ih

end LeanBatfish.Theory.System
