import LeanBatfishLib

/-!
# Eventually-always properties of runs, propagated by updates
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

/-- Router `i` satisfies `Q` from some time on. -/
def EA (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (Q : S.State → Prop) : Prop :=
  ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [run]

theorem fresh_list {ψ : Schedule n} (hf : ψ.Fair) (i : Fin n) (ks : List (Fin n)) (T : Nat) :
    ∃ T', ∀ s, T' ≤ s → ∀ k ∈ ks, T ≤ ψ.dataTime s i k := by
  induction ks with
  | nil => exact ⟨0, fun _ _ k hk => by cases hk⟩
  | cons a as ih =>
    obtain ⟨T1, h1⟩ := ih
    obtain ⟨T2, h2⟩ := hf.2 i a T
    refine ⟨max T1 T2, fun s hs k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h2 s (by omega)
    · exact h1 s (by omega) k hk

theorem ea_list {ψ : Schedule n} {env : S.Env} {X : S.States}
    (reqs : List (Fin n × (S.State → Prop)))
    (h : ∀ p ∈ reqs, S.EA ψ env X p.1 p.2) :
    ∃ T, ∀ t, T ≤ t → ∀ p ∈ reqs, p.2 (S.run ψ env X t p.1) := by
  induction reqs with
  | nil => exact ⟨0, fun _ _ p hp => by cases hp⟩
  | cons a as ih =>
    obtain ⟨T1, h1⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    obtain ⟨T2, h2⟩ := h a List.mem_cons_self
    refine ⟨max T1 T2, fun t ht p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h2 t (by omega)
    · exact h1 t (by omega) p hp

/-- **Propagation.** If an update of router `i` yields `Q` whenever the routers satisfy the
invariant `Inv` and the states it reads satisfy the requirements `reqs`, each of which holds
from some time on, then `Q` holds of `i` from some time on. -/
theorem ea_of_update {ψ : Schedule n} (hf : ψ.Fair) {env : S.Env} {X : S.States}
    (Inv : Fin n → S.State → Prop) (hInv : ∀ t k, Inv k (S.run ψ env X t k))
    (i : Fin n) (reqs : List (Fin n × (S.State → Prop)))
    (hreqs : ∀ p ∈ reqs, S.EA ψ env X p.1 p.2) (Q : S.State → Prop)
    (hQ : ∀ (Y : S.States) t, (∀ k, Inv k (Y k)) → (∀ p ∈ reqs, p.2 (Y p.1)) →
      Q (S.update i Y (env t i))) :
    S.EA ψ env X i Q := by
  obtain ⟨T0, h0⟩ := S.ea_list reqs hreqs
  obtain ⟨T1, h1⟩ := fresh_list hf i (reqs.map (·.1)) T0
  obtain ⟨t2, ht2, hact⟩ := hf.1 i T1
  have hupd : ∀ s, T1 ≤ s + 1 → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i) := by
    intro s hs ha
    rw [run_succ, if_pos ha]
    refine hQ _ _ (fun k => hInv _ k) (fun p hp => ?_)
    exact h0 _ (h1 (s + 1) hs p.1 (List.mem_map_of_mem hp)) p hp
  refine ⟨t2, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ s ih =>
    by_cases ha : ψ.active (s + 1) i = true
    · exact hupd s (by omega) ha
    · rcases Nat.lt_or_ge s t2 with hlt | hge
      · have : s + 1 = t2 := by omega
        rw [this] at ha; exact absurd hact ha
      · rw [run_succ, if_neg ha]; exact ih hge

/-- Eventually-always properties of all routers hold together from some time on. -/
theorem ea_all {ψ : Schedule n} {env : S.Env} {X : S.States} (Q : Fin n → S.State → Prop)
    (h : ∀ i, S.EA ψ env X i (Q i)) : ∃ T, ∀ t, T ≤ t → ∀ i, Q i (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := S.ea_list ((List.finRange n).map fun i => (i, Q i))
    (fun p hp => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact h i)
  exact ⟨T, fun t ht i => hT t ht (i, Q i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

end LeanBatfish.Theory.System
