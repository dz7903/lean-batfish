import LeanBatfish

/-! Generic liveness facts about runs of a routing system. -/

namespace FatTreeTrial

open LeanBatfish.Theory

/-- Eventually forever. -/
def EvAlways (P : Nat → Prop) : Prop := ∃ T, ∀ t, T ≤ t → P t

theorem evAlways_list {α : Type} (L : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ L, EvAlways (P a)) : ∃ T, ∀ a ∈ L, ∀ t, T ≤ t → P a t := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨T1, h1⟩ := h x (by simp)
    obtain ⟨T2, h2⟩ := ih (fun a ha => h a (by simp [ha]))
    refine ⟨max T1 T2, fun a ha t ht => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1 t (by omega)
    · exact h2 a ha t (by omega)

variable {n : Nat} (S : System n)

/-- If router `i` updates infinitely often, reads fresh states of the routers `D`, and every
update made once those routers' states satisfy `P` gives a state satisfying `Q`, then the
state of `i` eventually always satisfies `Q`. -/
theorem evAlways_update (ψ : Schedule n) (env : S.Env) (X0 : S.States) (i : Fin n)
    (D : List (Fin n)) (hlive : ψ.Live i) (hfresh : ∀ k ∈ D, ψ.Fresh i k)
    (P : Fin n → S.State → Prop) (hP : ∀ k ∈ D, EvAlways fun t => P k (S.run ψ env X0 t k))
    (Q : S.State → Prop)
    (hstep : ∀ t, ψ.active (t + 1) i = true →
      (∀ k ∈ D, P k (S.run ψ env X0 (ψ.dataTime (t + 1) i k) k)) →
      Q (S.run ψ env X0 (t + 1) i)) :
    EvAlways fun t => Q (S.run ψ env X0 t i) := by
  obtain ⟨T, hT⟩ := evAlways_list D (fun k t => P k (S.run ψ env X0 t k)) hP
  obtain ⟨T', hT'⟩ := evAlways_list D (fun k s => T ≤ ψ.dataTime s i k)
    (fun k hk => hfresh k hk T)
  obtain ⟨t0, ht0, hact⟩ := hlive T'
  refine ⟨t0, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
  clear ht
  induction d with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t0 = s + 1 := ⟨t0 - 1, by omega⟩
    subst hs
    exact hstep s hact fun k hk => hT k hk _ (hT' k hk _ (by omega))
  | succ d ih =>
    rw [← Nat.add_assoc]
    by_cases ha : ψ.active (t0 + d + 1) i = true
    · exact hstep _ ha fun k hk => hT k hk _ (hT' k hk _ (by omega))
    · have : S.run ψ env X0 (t0 + d + 1) i = S.run ψ env X0 (t0 + d) i := by
        rw [System.run]; simp [ha]
      rw [this]; exact ih


theorem run_succ_active (ψ : Schedule n) (env : S.Env) (X0 : S.States) {t : Nat} {i : Fin n}
    (ha : ψ.active (t + 1) i = true) :
    S.run ψ env X0 (t + 1) i =
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [ha]

end FatTreeTrial
