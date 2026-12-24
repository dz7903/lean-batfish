import LeanBatfish

/-!
# Generic facts about runs: eventually-forever properties
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish.Theory

/-- `P` holds from some time on. -/
def EvF (P : Nat → Prop) : Prop := ∃ T, ∀ t, T ≤ t → P t

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [System.run]

/-- If every update of router `i` from time `T` on gives a state satisfying `Q`, and `i`
updates infinitely often, `Q` eventually holds of `i` forever. -/
theorem evf_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (hlive : ψ.Live i) (T : Nat)
    (hstep : ∀ s, T ≤ s →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime s i k) k) (env s i))) :
    EvF fun t => Q (S.run ψ env X t i) := by
  obtain ⟨t2, ht2, hact⟩ := hlive T
  have key : ∀ d, Q (S.run ψ env X (t2 + d) i) := by
    intro d
    induction d with
    | zero =>
      cases t2 with
      | zero => omega
      | succ t =>
        rw [Nat.add_zero, run_succ, hact]
        exact hstep _ (by omega)
    | succ d ih =>
      rw [show t2 + (d + 1) = (t2 + d) + 1 by omega, run_succ]
      split
      · exact hstep _ (by omega)
      · exact ih
  refine ⟨t2, fun t ht => ?_⟩
  have := key (t - t2)
  rwa [show t2 + (t - t2) = t by omega] at this

/-- What a router reads over a working link eventually satisfies what eventually holds
forever. -/
theorem evf_reads (ψ : Schedule n) (i k : Fin n) (hf : ψ.Fresh i k) {P : Nat → Prop}
    (hP : EvF P) : EvF fun s => P (ψ.dataTime s i k) := by
  obtain ⟨T, hT⟩ := hP
  obtain ⟨t', ht'⟩ := hf T
  exact ⟨t', fun s hs => hT _ (ht' s hs)⟩

theorem evf_and {P Q : Nat → Prop} (hP : EvF P) (hQ : EvF Q) : EvF fun t => P t ∧ Q t := by
  obtain ⟨T1, h1⟩ := hP
  obtain ⟨T2, h2⟩ := hQ
  exact ⟨max T1 T2, fun t ht => ⟨h1 t (by omega), h2 t (by omega)⟩⟩

theorem evf_mono {P Q : Nat → Prop} (hP : EvF P) (h : ∀ t, P t → Q t) : EvF Q := by
  obtain ⟨T, hT⟩ := hP
  exact ⟨T, fun t ht => h t (hT t ht)⟩

theorem evf_list {α : Type} (P : α → Nat → Prop) :
    ∀ l : List α, (∀ a ∈ l, EvF (P a)) → EvF fun t => ∀ a ∈ l, P a t
  | [], _ => ⟨0, fun _ _ a ha => by cases ha⟩
  | a :: l, h => by
    obtain ⟨T, hT⟩ := evf_and (h a (by simp)) (evf_list P l fun b hb => h b (by simp [hb]))
    exact ⟨T, fun t ht b hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hT t ht).1
      · exact (hT t ht).2 b hb⟩

end FatTree.Irregular.K4.Trial
