import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Sched

/-! # The runs: safety at all times, then convergence level by level -/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

theorem rget (i : Fin N.size) : N.routers[i] = N.routers[i.val]! := by
  rw [getElem!_pos N.routers i.val i.isLt]; rfl

theorem lt20 (i : Fin N.size) : i.val < 20 := by
  have := i.isLt; have h := size_eq; omega

theorem update_eq (i : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N i x) :
    ∃ st, N.routers[i.val]!.step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, h1, h2⟩ := update_ok N stepCheck_ok i Y #[] (by simp)
  rw [rget] at h1
  exact ⟨st, h1, h2⟩

theorem states_keeps (Y : Fin N.size → RouterState) (hY : ∀ i : Fin N.size, KeepsBlock blk (U i.val) (Y i))
    (k : Nat) : KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  by_cases h : k < N.size
  · rw [dif_pos h]; exact hY ⟨k, h⟩
  · rw [dif_neg h]; exact keepsBlock_empty

theorem states_at (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  unfold Network.states
  rw [dif_pos i.isLt]

theorem keeps_always (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t (i : Fin N.size), KeepsBlock blk (U i.val) (N.system.run ψ env N.init t i) := by
  refine System.run_invariant_adm N.system (Quiet N) (fun i s => KeepsBlock blk (U i.val) s)
    N.init (fun _ => keepsBlock_empty) ?_ ψ env henv
  intro i Y x hx hall
  obtain ⟨st, hstep, hupd⟩ := update_eq i Y x hx
  rw [hupd]
  have hidx := index_of (lt20 i)
  have := step_block (menu := menu0) hstep (blockCheck_of (lt20 i))
    (by rw [hidx]; exact states_keeps Y hall _) (by simp)
    (fun l _ => states_keeps Y hall _) (fun l _ => states_keeps Y hall _)
    (fun l _ => states_keeps Y hall _)
  rwa [hidx] at this

theorem post_of_step {i : Nat} {X : Nat → RouterState} {st : RouterState}
    (h : N.routers[i]!.step N.routers X #[] = .ok st) : PostMain i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  exact ⟨_, hmain.trans (by rw [Array.append_assoc, Array.append_assoc, Array.append_assoc, Array.append_assoc])⟩

theorem dd_le : ∀ k, k < 20 → dd k ≤ 4 := by decide

theorem main : N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  intro ψ hfair env henv
  have hlive : ∀ i, ψ.Live i := hfair.1
  have hkeep := keeps_always ψ env henv
  have hpost : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t →
      PostMain i.val (N.system.run ψ env N.init t i) := by
    intro i
    apply eventually_of_active N.system ψ env N.init i (PostMain i.val) (hlive i) 0
    intro t _ _
    obtain ⟨st, hstep, hupd⟩ := update_eq i _ _ (henv (t + 1) i)
    rw [hupd]; exact post_of_step hstep
  obtain ⟨Tp, hTp⟩ := exists_forall_fin hpost
  -- an update reading Good neighbors makes a router Good
  have hupdGood : ∀ (i : Fin N.size) (Tprev : Nat), (∀ t, Tprev ≤ t → ∀ k : Fin N.size,
      dd k.val + 1 = dd i.val → Good k.val (N.system.run ψ env N.init t k)) →
      ∃ T, ∀ t, T ≤ t → Good i.val (N.system.run ψ env N.init t i) := by
    intro i Tprev hprev
    obtain ⟨T', hT'⟩ := reads_recent ψ hfair i (max Tprev Tp)
    apply eventually_of_active N.system ψ env N.init i (Good i.val) (hlive i) T'
    intro t ht _
    obtain ⟨st, hstep, hupd⟩ := update_eq i _ _ (henv (t + 1) i)
    rw [hupd]
    have hrd : ∀ k, max Tprev Tp ≤ ψ.dataTime (t + 1) i k := hT' (t + 1) (by omega)
    have hY : ∀ k : Fin N.size, KeepsBlock blk (U k.val)
        (N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) := fun k => hkeep _ k
    have hpostY : PostMain i.val (N.states (fun k => N.system.run ψ env N.init
        (ψ.dataTime (t + 1) i k) k) i.val) := by
      erw [states_at]
      exact hTp _ (Nat.le_trans (Nat.le_max_right _ _) (hrd i)) i
    by_cases h12 : i.val = 12
    · rw [h12] at hstep hpostY ⊢
      exact good_step_12 hstep (states_keeps _ hY) hpostY
    · refine good_step_other (lt20 i) h12 hstep (states_keeps _ hY) hpostY ?_
      intro k hk hd
      have hkN : k < N.size := by rw [size_eq]; exact hk
      have := hprev _ (Nat.le_trans (Nat.le_max_left _ _) (hrd ⟨k, hkN⟩)) ⟨k, hkN⟩ hd
      rw [show k = (⟨k, hkN⟩ : Fin N.size).val from rfl]
      erw [states_at]
      exact this
  -- level by level
  have hlevel : ∀ d, ∃ T, ∀ t, T ≤ t → ∀ i : Fin N.size, dd i.val < d →
      Good i.val (N.system.run ψ env N.init t i) := by
    intro d
    induction d with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ d ih =>
      obtain ⟨Tprev, hTprev⟩ := ih
      have := exists_forall_fin (P := fun i t => dd i.val < d + 1 →
          Good i.val (N.system.run ψ env N.init t i)) (fun i => by
        by_cases hlt : dd i.val < d
        · exact ⟨Tprev, fun t ht _ => hTprev t ht i hlt⟩
        · by_cases heq : dd i.val = d
          · obtain ⟨T, hT⟩ := hupdGood i Tprev (fun t ht k hk => hTprev t ht k (by omega))
            exact ⟨T, fun t ht _ => hT t ht⟩
          · exact ⟨0, fun t _ h => absurd h (by omega)⟩)
      obtain ⟨T, hT⟩ := this
      exact ⟨T, fun t ht i h => hT t ht i h⟩
  obtain ⟨T, hT⟩ := hlevel 5
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨⟨r, hr, hrn, _⟩, _⟩ := hT t ht i (by have := dd_le i.val (lt20 i); omega)
  exact ⟨r, hr, hrn⟩

end FatTreeTrial
