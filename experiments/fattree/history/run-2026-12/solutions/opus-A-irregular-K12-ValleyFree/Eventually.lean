import LeanBatfishLib

/-!
# Eventually stable facts, by ranks

Facts about single routers, ranked: a fact of rank `r` holds after any update made while every
fact of lower rank holds of the states read (and a per-router invariant holds). Under a fair
schedule, every fact then holds from some time on.
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

theorem le_foldr_max {α : Type} (f : α → Nat) :
    ∀ (l : List α), ∀ x ∈ l, f x ≤ l.foldr (fun a m => max (f a) m) 0
  | [], x, hx => by cases hx
  | a :: as, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max f as x hx) (Nat.le_max_right _ _)

theorem fin_bound (f : Fin n → Nat) : ∃ M, ∀ i, f i ≤ M :=
  ⟨_, fun i => le_foldr_max f (List.finRange n) i (List.mem_finRange i)⟩

/-- One rank: once the lower facts hold forever, the facts of this rank hold forever. -/
theorem eventually_step (Adm : Fin n → S.Input → Prop) (Inv : Fin n → S.State → Prop)
    (X : S.States) (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env)
    (hinvt : ∀ t i, Inv i (S.run ψ env X t i))
    (henv : ∀ t i, Adm i (env t i))
    (Low : S.States → Prop) (Q : Fin n → S.State → Prop)
    (hQ : ∀ i Y x, Adm i x → (∀ k, Inv k (Y k)) → Low Y → Q i (S.update i Y x))
    (T : Nat)
    (hLow : ∀ (Y : S.States), (∀ k, ∃ t, T ≤ t ∧ Y k = S.run ψ env X t k) → Low Y) :
    ∃ T', ∀ t, T' ≤ t → ∀ i, Q i (S.run ψ env X t i) := by
  have hfresh : ∀ i k, ∃ t', ∀ s, t' ≤ s → T ≤ ψ.dataTime s i k := fun i k => hψ.2 i k T
  obtain ⟨M, hM⟩ := fin_bound (fun i : Fin n =>
    (Classical.choose (fin_bound (fun k => Classical.choose (hfresh i k)))))
  have hfr : ∀ i k s, M ≤ s → T ≤ ψ.dataTime s i k := by
    intro i k s hs
    apply Classical.choose_spec (hfresh i k) s
    exact Nat.le_trans (Classical.choose_spec (fin_bound (fun k => Classical.choose (hfresh i k))) k)
      (Nat.le_trans (hM i) hs)
  have hact : ∀ i, ∃ a, M + T < a ∧ ψ.active a i = true := fun i => hψ.1 i (M + T)
  obtain ⟨A, hA⟩ := fin_bound (fun i => Classical.choose (hact i))
  refine ⟨A, fun t ht i => ?_⟩
  obtain ⟨a, ⟨hlt, hactive⟩, haA⟩ : ∃ a, (M + T < a ∧ ψ.active a i = true) ∧ a ≤ A :=
    ⟨_, Classical.choose_spec (hact i), hA i⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = a + d := ⟨t - a, by omega⟩
  clear ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, a = s + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_zero, run]; simp only [hactive, ↓reduceIte]
    apply hQ i _ _ (henv _ _) (fun k => hinvt _ k)
    apply hLow
    intro k
    exact ⟨_, hfr i k (s + 1) (by omega), rfl⟩
  | succ d ih =>
    rw [← Nat.add_assoc, run]
    dsimp only
    split
    · apply hQ i _ _ (henv _ _) (fun k => hinvt _ k)
      apply hLow
      intro k
      exact ⟨_, hfr i k (a + d + 1) (by omega), rfl⟩
    · exact ih

end LeanBatfish.Theory.System
