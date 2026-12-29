import LeanBatfish

/-!
# Eventually-forever properties of runs

Generic facts about runs of a routing system under a fair schedule:

* `bound_list`, `bound_fin`: finitely many "eventually forever" facts hold together from some
  time on;
* `eventually_of_deps`: if router `i`'s update yields `R` whenever the states it reads of the
  routers `ks` satisfy `P`, and each of those eventually satisfies `P` forever, then `i`
  eventually satisfies `R` forever.
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Theory

theorem bound_list {α : Type} (ks : List α) (Q : α → Nat → Prop)
    (h : ∀ k ∈ ks, ∃ T, ∀ t, T ≤ t → Q k t) : ∃ T, ∀ k ∈ ks, ∀ t, T ≤ t → Q k t := by
  induction ks with
  | nil => exact ⟨0, fun k hk => by simp at hk⟩
  | cons a as ih =>
    obtain ⟨Ta, ha⟩ := h a (by simp)
    obtain ⟨Ts, hs⟩ := ih fun k hk => h k (by simp [hk])
    refine ⟨max Ta Ts, fun k hk t ht => ?_⟩
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ha t (Nat.le_trans (Nat.le_max_left _ _) ht)
    · exact hs k hk t (Nat.le_trans (Nat.le_max_right _ _) ht)

theorem bound_fin {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ k, ∃ T, ∀ t, T ≤ t → Q k t) :
    ∃ T, ∀ k, ∀ t, T ≤ t → Q k t := by
  obtain ⟨T, hT⟩ := bound_list (List.finRange n) Q fun k _ => h k
  exact ⟨T, fun k => hT k (List.mem_finRange k)⟩

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- Router `i` eventually satisfies `R` forever, when every update of `i` that reads states of
the routers `ks` satisfying `P` yields `R`, and each of them eventually satisfies `P` forever. -/
theorem eventually_of_deps (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (X : S.States)
    (i : Fin n) (ks : List (Fin n)) (P : Fin n → S.State → Prop) (R : S.State → Prop)
    (hdeps : ∀ k ∈ ks, ∃ T, ∀ t, T ≤ t → P k (S.run ψ env X t k))
    (hstep : ∀ t, (∀ k ∈ ks, P k (S.run ψ env X (ψ.dataTime (t + 1) i k) k)) →
      R (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → R (S.run ψ env X t i) := by
  obtain ⟨T0, hT0⟩ := bound_list ks _ hdeps
  obtain ⟨T1, hT1⟩ := bound_list ks (fun k s => T0 ≤ ψ.dataTime s i k)
    fun k _ => hψ.2 i k T0
  obtain ⟨ta, hta, hact⟩ := hψ.1 i T1
  refine ⟨ta, fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction m with
  | zero =>
    obtain ⟨t', rfl⟩ : ∃ t', ta = t' + 1 := ⟨ta - 1, by omega⟩
    rw [Nat.add_zero, run_succ]; simp only [hact, ↓reduceIte]
    exact hstep t' fun k hk => hT0 k hk _ (hT1 k hk _ (by omega))
  | succ m ih =>
    rw [← Nat.add_assoc, run_succ]
    split
    · exact hstep (ta + m) fun k hk => hT0 k hk _ (hT1 k hk _ (by omega))
    · exact ih (by omega)

end Company.Trial
