import LeanBatfishLib

/-! Eventually-stable predicates of single routers spread along working links. -/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

/-- Router `i`'s state satisfies `P` from some time on. -/
def EA (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop) : Prop :=
  ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i)

theorem ea_common (ψ : Schedule n) (env : S.Env) (X : S.States) :
    ∀ D : List (Fin n × (S.State → Prop)), (∀ d ∈ D, S.EA ψ env X d.1 d.2) →
      ∃ T, ∀ d ∈ D, ∀ t, T ≤ t → d.2 (S.run ψ env X t d.1)
  | [], _ => ⟨0, by simp⟩
  | d :: D, h => by
    obtain ⟨T1, h1⟩ := h d (by simp)
    obtain ⟨T2, h2⟩ := ea_common ψ env X D (fun d' hd' => h d' (by simp [hd']))
    refine ⟨max T1 T2, fun d' hd' t ht => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact h1 t (by omega)
    · exact h2 d' hd' t (by omega)

theorem fresh_common (ψ : Schedule n) (i : Fin n) (T : Nat) :
    ∀ D : List (Fin n × (S.State → Prop)), (∀ d ∈ D, ψ.Fresh i d.1) →
      ∃ T', ∀ d ∈ D, ∀ s, T' ≤ s → T ≤ ψ.dataTime s i d.1
  | [], _ => ⟨0, by simp⟩
  | d :: D, h => by
    obtain ⟨T1, h1⟩ := h d (by simp) T
    obtain ⟨T2, h2⟩ := fresh_common ψ i T D (fun d' hd' => h d' (by simp [hd']))
    refine ⟨max T1 T2, fun d' hd' s hs => ?_⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact h1 s (by omega)
    · exact h2 d' hd' s (by omega)

/-- If router `i` updates infinitely often, reads fresh states of the routers of `D`, which
eventually satisfy their predicates, and its update gives `P` whenever they do (and every
router satisfies the invariant `Inv`), then `P` eventually holds forever at `i`. -/
theorem ea_of_deps (Adm : Fin n → S.Input → Prop) (ψ : Schedule n) (env : S.Env)
    (henv : ∀ t i, Adm i (env t i)) (X : S.States) (Inv : Fin n → S.State → Prop)
    (hinv : ∀ t k, Inv k (S.run ψ env X t k)) (i : Fin n) (hlive : ψ.Live i)
    (D : List (Fin n × (S.State → Prop))) (hfresh : ∀ d ∈ D, ψ.Fresh i d.1)
    (hD : ∀ d ∈ D, S.EA ψ env X d.1 d.2) (P : S.State → Prop)
    (hstep : ∀ (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ d ∈ D, d.2 (Y d.1)) →
      P (S.update i Y x)) :
    S.EA ψ env X i P := by
  obtain ⟨T0, h0⟩ := S.ea_common ψ env X D hD
  obtain ⟨T1, h1⟩ := S.fresh_common ψ i T0 D hfresh
  obtain ⟨t1, ht1, hact⟩ := hlive T1
  have hupd : ∀ s, T1 < s → ψ.active s i = true → P (S.run ψ env X s i) := by
    intro s hs ha
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [run]
    dsimp only
    rw [if_pos ha]
    apply hstep _ _ (henv _ _)
    · intro k; exact hinv _ k
    · intro d hd
      exact h0 d hd _ (h1 d hd _ (by omega))
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, t = t1 + m := ⟨t - t1, by omega⟩
  clear ht
  induction m with
  | zero => exact hupd t1 ht1 hact
  | succ m ih =>
    by_cases ha : ψ.active (t1 + m + 1) i = true
    · exact hupd _ (by omega) ha
    · have : S.run ψ env X (t1 + m + 1) i = S.run ψ env X (t1 + m) i := by
        rw [run]; dsimp only; rw [if_neg ha]
      rw [Nat.add_succ, this]
      exact ih

end LeanBatfish.Theory.System
