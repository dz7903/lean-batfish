import LeanBatfish.Theory.Dynamics

/-!
# Eventually-always facts about runs

A router that updates infinitely often, and whose every update after some time gives a state
satisfying `Q`, satisfies `Q` from some time on.
-/

namespace FatTree.Trial

open LeanBatfish.Theory

variable {n : Nat} {S : System n}

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- If every update of `i` from time `T` on gives a state satisfying `Q`, and `i` updates
infinitely often, `Q` holds of `i` from some time on. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (hlive : ψ.Live i) (T : Nat)
    (hgood : ∀ s, T ≤ s + 1 → ψ.active (s + 1) i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ s ih =>
    rw [run_succ]
    split
    · exact hgood s (by omega) ‹_›
    · rcases Nat.lt_or_ge s t1 with h | h
      · have : t1 = s + 1 := by omega
        subst this; exact absurd hact ‹_›
      · exact ih h

/-- What `i` reads of `k` is eventually from after `T`, on a working link. -/
theorem fresh_after {ψ : Schedule n} {i k : Fin n} (h : ψ.Fresh i k) (T : Nat) :
    ∃ T', ∀ s, T' ≤ s → T ≤ ψ.dataTime s i k := h T

/-- An eventually-always property, read on a working link, is eventually always read. -/
theorem read_eventually (ψ : Schedule n) (env : S.Env) (X : S.States) {i k : Fin n}
    (h : ψ.Fresh i k) (P : S.State → Prop) (hP : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t k)) :
    ∃ T', ∀ s, T' ≤ s → P (S.run ψ env X (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨T', hT'⟩ := h T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

end FatTree.Trial
