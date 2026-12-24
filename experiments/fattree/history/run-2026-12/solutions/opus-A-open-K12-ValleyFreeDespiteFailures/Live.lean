import LeanBatfishLib

/-!
# Eventually stable properties of one router

If a router updates infinitely often and the links it depends on work, an update property
(`Q` holds after any update that reads states satisfying `P`) becomes eventually stable, once
the routers it reads satisfy `P` forever.
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

theorem fresh_all (ψ : Schedule n) (i : Fin n) (T : Nat) :
    ∀ R : List (Fin n), (∀ k ∈ R, ψ.Fresh i k) →
      ∃ T1, ∀ s, T1 ≤ s → ∀ k ∈ R, T ≤ ψ.dataTime s i k
  | [], _ => ⟨0, fun _ _ _ hk => by cases hk⟩
  | k :: R, h => by
    obtain ⟨t1, ht1⟩ := h k (List.mem_cons_self) T
    obtain ⟨T1, hT1⟩ := fresh_all ψ i T R (fun k hk => h k (List.mem_cons_of_mem _ hk))
    refine ⟨max t1 T1, fun s hs k' hk' => ?_⟩
    rcases List.mem_cons.mp hk' with rfl | hk'
    · exact ht1 s (Nat.le_trans (Nat.le_max_left _ _) hs)
    · exact hT1 s (Nat.le_trans (Nat.le_max_right _ _) hs) k' hk'

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X t i := by
  rw [run]

/-- **Update properties become eventually stable.** -/
theorem eventually_of_step (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (hlive : ψ.Live i) (R : List (Fin n)) (hfresh : ∀ k ∈ R, ψ.Fresh i k)
    (P : Fin n → S.State → Prop) (T : Nat)
    (hP : ∀ k ∈ R, ∀ t, T ≤ t → P k (S.run ψ env X t k)) (Q : S.State → Prop)
    (hupd : ∀ t, (∀ k ∈ R, P k (S.run ψ env X (ψ.dataTime (t + 1) i k) k)) →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨T1, hT1⟩ := fresh_all ψ i T R hfresh
  obtain ⟨ta, hta, hact⟩ := hlive T1
  have hread : ∀ t, T1 ≤ t + 1 → ∀ k ∈ R, P k (S.run ψ env X (ψ.dataTime (t + 1) i k) k) :=
    fun t ht k hk => hP k hk _ (hT1 _ ht k hk)
  refine ⟨ta, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = ta + d := ⟨t - ta, by omega⟩
  induction d with
  | zero =>
    obtain ⟨t0, rfl⟩ : ∃ t0, ta = t0 + 1 := ⟨ta - 1, by omega⟩
    rw [run_succ, if_pos hact]
    exact hupd t0 (hread t0 (by omega))
  | succ d ih =>
    rw [show ta + (d + 1) = (ta + d) + 1 by omega, run_succ]
    split
    · exact hupd _ (hread _ (by omega))
    · exact ih (by omega)

end LeanBatfish.Theory.System
