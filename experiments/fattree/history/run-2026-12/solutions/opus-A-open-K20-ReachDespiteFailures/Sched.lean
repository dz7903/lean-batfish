import LeanBatfish

/-!
# Eventually, under schedules that are fair except on some links
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- If every update of router `i` from some time on gives a state satisfying `G`, and `i`
updates infinitely often, then from some time on its state satisfies `G`. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X0 : S.States) (i : Fin n)
    (G : S.State → Prop) (hlive : ψ.Live i)
    (hR : ∃ T0, ∀ t, T0 ≤ t → ψ.active (t + 1) i = true →
      G (S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → G (S.run ψ env X0 t i) := by
  obtain ⟨T0, hT0⟩ := hR
  obtain ⟨t1, ht1, hact⟩ := hlive T0
  obtain ⟨u, rfl⟩ : ∃ u, t1 = u + 1 := ⟨t1 - 1, by omega⟩
  refine ⟨u + 1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = u + 1 + d := ⟨t - (u + 1), by omega⟩
  clear ht
  induction d with
  | zero =>
    rw [Nat.add_zero, System.run]
    simp only [hact, ite_true]
    exact hT0 u (by omega) hact
  | succ d ih =>
    rw [show u + 1 + (d + 1) = (u + 1 + d) + 1 by omega, System.run]
    dsimp only
    split
    · rename_i h; exact hT0 _ (by omega) h
    · exact ih

/-- What a router reads over a working link eventually comes from times when the property
holds. -/
theorem reads_eventually (ψ : Schedule n) (env : S.Env) (X0 : S.States) (i k : Fin n)
    (Q : S.State → Prop) (hf : ψ.Fresh i k) (hQ : ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X0 t k)) :
    ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) := by
  obtain ⟨T1, hT1⟩ := hQ
  obtain ⟨T2, hT2⟩ := hf T1
  exact ⟨T2, fun t ht => hT1 _ (hT2 (t + 1) (by omega))⟩

theorem eventually_and {P Q : Nat → Prop} (hP : ∃ T, ∀ t, T ≤ t → P t)
    (hQ : ∃ T, ∀ t, T ≤ t → Q t) : ∃ T, ∀ t, T ≤ t → P t ∧ Q t := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

theorem eventually_list {α : Type} (P : α → Nat → Prop) :
    ∀ (l : List α), (∀ a ∈ l, ∃ T, ∀ t, T ≤ t → P a t) → ∃ T, ∀ a ∈ l, ∀ t, T ≤ t → P a t := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, fun a ha => by cases ha⟩
  | cons x xs ih =>
    intro h
    obtain ⟨T1, h1⟩ := h x (List.mem_cons_self ..)
    obtain ⟨T2, h2⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨max T1 T2, fun a ha t ht => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1 t (by omega)
    · exact h2 a ha t (by omega)

end FatTree.Open.K20.Trial
