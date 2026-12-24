import LeanBatfish

/-! Generic facts about runs: what holds eventually forever, layer by layer. -/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish.Theory

/-- Finitely many eventual facts hold together from some time on. -/
theorem uniform {n : Nat} (f : Fin n → Nat → Prop) (mono : ∀ k a b, a ≤ b → f k a → f k b)
    (h : ∀ k, ∃ T, f k T) : ∃ T, ∀ k, f k T := by
  have : ∀ l : List (Fin n), ∃ T, ∀ k ∈ l, f k T := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨Ta, hTa⟩ := h a
      refine ⟨max T Ta, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact mono _ _ _ (Nat.le_max_right _ _) hTa
      · exact mono _ _ _ (Nat.le_max_left _ _) (hT k hk)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun k => hT k (List.mem_finRange k)⟩

variable {n : Nat} (S : System n)

/-- `P` holds of router `i` from some time on. -/
def EvF (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop) : Prop :=
  ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i)

theorem EvF.and {S : System n} {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n}
    {P Q : S.State → Prop} (hP : EvF S ψ env X i P) (hQ : EvF S ψ env X i Q) :
    EvF S ψ env X i (fun x => P x ∧ Q x) := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

theorem EvF.mono {S : System n} {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n}
    {P Q : S.State → Prop} (hP : EvF S ψ env X i P) (h : ∀ x, P x → Q x) :
    EvF S ψ env X i Q := by
  obtain ⟨T, hT⟩ := hP
  exact ⟨T, fun t ht => h _ (hT t ht)⟩

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- **One layer.** If every router `k` eventually forever satisfies `P k`, and an update of
router `i` from states satisfying them gives `Q`, then `i` eventually forever satisfies `Q`. -/
theorem layer (Adm : Fin n → S.Input → Prop) (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env)
    (henv : ∀ t i, Adm i (env t i)) (X : S.States) (i : Fin n)
    (P : Fin n → S.State → Prop) (Q : S.State → Prop)
    (hP : ∀ k, EvF S ψ env X k (P k))
    (hQ : ∀ (Y : S.States) x, Adm i x → (∀ k, P k (Y k)) → Q (S.update i Y x)) :
    EvF S ψ env X i Q := by
  obtain ⟨T, hT⟩ := uniform (fun k T => ∀ t, T ≤ t → P k (S.run ψ env X t k))
    (fun k a b hab h t ht => h t (Nat.le_trans hab ht)) hP
  obtain ⟨t1, ht1⟩ := uniform (fun k t' => ∀ s, t' ≤ s → T ≤ ψ.dataTime s i k)
    (fun k a b hab h s hs => h s (Nat.le_trans hab hs)) (fun k => hψ.2 i k T)
  obtain ⟨t2, ht2, hact⟩ := hψ.1 i t1
  have key : ∀ s, t1 < s + 1 → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [run_succ, if_pos ha]
    exact hQ _ _ (henv _ _) fun k => hT k _ (ht1 k (s + 1) (Nat.le_of_lt hs))
  have hd : ∀ d, Q (S.run ψ env X (t2 + d) i) := by
    intro d
    induction d with
    | zero =>
      match t2, ht2, hact with
      | s + 1, hs, ha => exact key s hs ha
    | succ d ih =>
      by_cases ha : ψ.active (t2 + d + 1) i = true
      · exact key (t2 + d) (by omega) ha
      · rw [← Nat.add_assoc, run_succ, if_neg ha]; exact ih
  refine ⟨t2, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hd d

end FatTree.Irregular.K4.Sol
