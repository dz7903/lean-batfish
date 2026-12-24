import LeanBatfish

/-!
# Facts about runs under a fair schedule

* `eventually_of_updates`: if every update of router `i` after time `T1` gives a state with `P`,
  then from some time on router `i` always has `P` (it updates again after `T1`);
* `fresh`: what a router reads of another becomes as recent as wanted;
* `uniform`: finitely many "eventually forever" facts hold together from some time on.
-/

namespace FatTree.Trial

open LeanBatfish.Theory

theorem eventually_of_updates {n : Nat} (S : System n) (ψ : Schedule n) (hfair : ψ.Fair)
    (env : S.Env) (X : S.States) (i : Fin n) (P : S.State → Prop) (T1 : Nat)
    (h : ∀ t, T1 ≤ t → ψ.active (t + 1) i = true →
      P (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨t', ht', hact⟩ := hfair.1 i T1
  refine ⟨t', fun t ht => ?_⟩
  suffices ∀ m, P (S.run ψ env X (t' + m) i) by
    have := this (t - t'); rwa [show t' + (t - t') = t by omega] at this
  intro m
  induction m with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [Nat.add_zero, System.run]
    dsimp only
    simp only [hact, ite_true]
    exact h s (by omega) hact
  | succ m ih =>
    rw [← Nat.add_assoc, System.run]
    dsimp only
    split
    · exact h _ (by omega) ‹_›
    · exact ih

theorem fresh {n : Nat} {ψ : Schedule n} (hfair : ψ.Fair) (i k : Fin n) (T : Nat) :
    ∃ T1, ∀ t, T1 ≤ t → T ≤ ψ.dataTime (t + 1) i k := by
  obtain ⟨t', ht'⟩ := hfair.2 i k T
  exact ⟨t', fun t ht => ht' (t + 1) (by omega)⟩

theorem uniform {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ i ∈ l, ∀ t, T ≤ t → P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun i hi => by cases hi⟩
    | cons a l ih =>
      obtain ⟨Ta, hTa⟩ := h a
      obtain ⟨Tl, hTl⟩ := ih
      refine ⟨max Ta Tl, fun i hi t ht => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hTa t (by omega)
      · exact hTl i hi t (by omega)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun i t ht => hT i (List.mem_finRange i) t ht⟩

end FatTree.Trial
