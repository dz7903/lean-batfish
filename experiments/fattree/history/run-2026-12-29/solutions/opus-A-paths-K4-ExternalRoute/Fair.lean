import LeanBatfish

/-!
# Eventual properties under fair schedules

If every update of router `i` that reads states satisfying `G` (and the invariant `Inv`)
gives a state satisfying `G' i`, and `G` eventually always holds, then `G'` eventually
always holds.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem fin_bound {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ k, ∃ t, ∀ s, t ≤ s → P k s) :
    ∃ t, ∀ k s, t ≤ s → P k s := by
  induction n with
  | zero => exact ⟨0, fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨t1, h1⟩ := ih (fun k s => P k.succ s) (fun k => h k.succ)
    obtain ⟨t0, h0⟩ := h 0
    refine ⟨max t0 t1, fun k s hs => ?_⟩
    refine Fin.cases ?_ (fun k => ?_) k
    · exact h0 s (Nat.le_trans (Nat.le_max_left _ _) hs)
    · exact h1 k s (Nat.le_trans (Nat.le_max_right _ _) hs)

theorem eventually_step (Adm : Fin n → S.Input → Prop) (X : S.States)
    (Inv : Fin n → S.State → Prop)
    (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (henv : ∀ t i, Adm i (env t i))
    (hinv : ∀ t i, Inv i (S.run ψ env X t i)) (G G' : Fin n → S.State → Prop)
    (hG : ∃ T, ∀ s, T ≤ s → ∀ k, G k (S.run ψ env X s k))
    (hstep : ∀ i (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ k, G k (Y k)) →
      G' i (S.update i Y x)) :
    ∃ T, ∀ s, T ≤ s → ∀ i, G' i (S.run ψ env X s i) := by
  obtain ⟨T, hT⟩ := hG
  have hfresh : ∀ i, ∃ t, ∀ k s, t ≤ s → T ≤ ψ.dataTime s i k := fun i =>
    fin_bound (fun k s => T ≤ ψ.dataTime s i k) (fun k => hψ.2 i k T)
  have hone : ∀ i, ∃ t, ∀ s, t ≤ s → G' i (S.run ψ env X s i) := by
    intro i
    obtain ⟨t1, ht1⟩ := hfresh i
    obtain ⟨t2, hlt, hact⟩ := hψ.1 i t1
    refine ⟨t2, fun s hs => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    clear hs
    induction d with
    | zero =>
      match t2, hlt, hact with
      | t + 1, hlt, hact =>
        rw [System.run]; dsimp only; rw [if_pos hact]
        exact hstep i _ _ (henv _ _) (fun k => hinv _ k)
          (fun k => hT _ (ht1 k _ (Nat.le_of_lt hlt)) k)
    | succ d ih =>
      rw [← Nat.add_assoc, System.run]; dsimp only
      split
      · exact hstep i _ _ (henv _ _) (fun k => hinv _ k)
          (fun k => hT _ (ht1 k _ (by omega)) k)
      · exact ih
  exact fin_bound (fun i s => G' i (S.run ψ env X s i)) hone |>.imp
    fun t h s hs i => h i s hs

end FatTree.Paths.K4.Trial
