import LeanBatfishLib

/-!
# Eventually-forever predicates spread along working links

A per-router predicate `Q i` that an update of `i` establishes whenever the routers it depends
on satisfy theirs holds from some time on, once those do, provided the links from them to `i`
work.
-/

namespace LeanBatfish.Theory.System

variable {n : Nat} (S : System n)

/-- The state of router `i` satisfies `Q` from some time on. -/
def EvForever (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (Q : S.State → Prop) :
    Prop :=
  ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i)

theorem run_succ_active (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n)
    (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [run]; simp [h]

theorem run_succ_inactive (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n)
    (h : ψ.active (t + 1) i = false) : S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [run]; simp [h]

/-- Finitely many eventual bounds have a common one. -/
theorem common_bound {α : Type} (D : List α) (P : α → Nat → Prop)
    (h : ∀ k ∈ D, ∃ T, ∀ t, T ≤ t → P k t) : ∃ T, ∀ k ∈ D, ∀ t, T ≤ t → P k t := by
  induction D with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨T1, h1⟩ := h a (by simp)
    obtain ⟨T2, h2⟩ := ih (fun k hk => h k (by simp [hk]))
    refine ⟨max T1 T2, fun k hk t ht => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h1 t (by omega)
    · exact h2 k hk t (by omega)

theorem spread (ψ : Schedule n) (F : List (Fin n × Fin n)) (hψ : ψ.FairExcept F)
    (Adm : Fin n → S.Input → Prop) (env : S.Env) (henv : ∀ t i, Adm i (env t i)) (X : S.States)
    (Inv : Fin n → S.State → Prop) (hInv : ∀ t k, Inv k (S.run ψ env X t k))
    (i : Fin n) (Qi : S.State → Prop) (D : List (Fin n × (S.State → Prop)))
    (hD : ∀ d ∈ D, (d.1, i) ∉ F)
    (hstep : ∀ (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ d ∈ D, d.2 (Y d.1)) →
      Qi (S.update i Y x))
    (hdeps : ∀ d ∈ D, S.EvForever ψ env X d.1 d.2) : S.EvForever ψ env X i Qi := by
  obtain ⟨T0, hT0⟩ := common_bound D (fun d t => d.2 (S.run ψ env X t d.1)) hdeps
  -- After `T1`, what `i` reads of each dependency is from `T0` on.
  obtain ⟨T1, hT1⟩ := common_bound D (fun d s => T0 ≤ ψ.dataTime s i d.1)
    (fun d hd => hψ.2 d.1 i (hD d hd) T0)
  obtain ⟨t', ht', hact⟩ := hψ.1 i T1
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t' + d := ⟨t - t', by omega⟩
  clear ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    rw [Nat.add_zero, run_succ_active S ψ env X s i hact]
    exact hstep _ _ (henv _ _) (fun k => hInv _ k)
      (fun d hd => hT0 d hd _ (hT1 d hd _ (by omega)))
  | succ d ih =>
    rw [← Nat.add_assoc]
    cases hactt : ψ.active (t' + d + 1) i with
    | false => rw [run_succ_inactive S ψ env X _ i hactt]; exact ih
    | true =>
      rw [run_succ_active S ψ env X _ i hactt]
      exact hstep _ _ (henv _ _) (fun k => hInv _ k)
        (fun d hd => hT0 d hd _ (hT1 d hd _ (by omega)))

end LeanBatfish.Theory.System
