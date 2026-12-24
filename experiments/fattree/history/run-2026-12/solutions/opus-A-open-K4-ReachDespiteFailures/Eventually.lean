import LeanBatfishLib

/-!
# Eventually from fresh reads

A router that updates infinitely often, and from some time on reads states that satisfy `Q`,
ends up satisfying `P` forever, when every update on states satisfying `Q` gives `P`.
-/

namespace FatTreeTrial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem eventually_of_reads (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i))
    (hlive : ψ.Live i) (P : S.State → Prop) (Q : S.States → Prop)
    (hQ : ∃ T, ∀ s, T ≤ s → Q (fun k => S.run ψ env X (ψ.dataTime s i k) k))
    (hstep : ∀ Y x, Adm i x → Q Y → P (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := hQ
  obtain ⟨a, ha, hact⟩ := hlive T
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = a + d := ⟨t - a, by omega⟩
  induction d with
  | zero =>
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [System.run]
    simp only [hact, ite_true]
    exact hstep _ _ (henv _ _) (hT _ (by omega))
  | succ d ih =>
    rw [← Nat.add_assoc, System.run]
    dsimp only
    split
    · exact hstep _ _ (henv _ _) (hT _ (by omega))
    · exact ih (by omega)

/-- What a router reads of a working link is eventually as recent as needed. -/
theorem reads_eventually (ψ : Schedule n) (env : S.Env) (X : S.States) {i k : Fin n}
    (hfresh : ψ.Fresh i k) {P : S.State → Prop}
    (hP : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t k)) :
    ∃ T, ∀ s, T ≤ s → P (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T', hT'⟩ := hfresh T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

/-- Two eventual facts hold together eventually. -/
theorem eventually_and {A B : Nat → Prop} (ha : ∃ T, ∀ t, T ≤ t → A t)
    (hb : ∃ T, ∀ t, T ≤ t → B t) : ∃ T, ∀ t, T ≤ t → A t ∧ B t := by
  obtain ⟨T1, h1⟩ := ha
  obtain ⟨T2, h2⟩ := hb
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

/-- Eventual facts about each of finitely many routers hold together eventually. -/
theorem eventually_forall {A : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → A i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, A i t := by
  induction n with
  | zero => exact ⟨0, fun _ _ i => i.elim0⟩
  | succ m ih =>
    obtain ⟨T1, h1⟩ := ih (A := fun i t => A i.castSucc t) (fun i => h i.castSucc)
    obtain ⟨T2, h2⟩ := h (Fin.last m)
    refine ⟨max T1 T2, fun t ht i => ?_⟩
    cases i using Fin.lastCases with
    | last => exact h2 t (by omega)
    | cast j => exact h1 t (by omega) j

end FatTreeTrial
