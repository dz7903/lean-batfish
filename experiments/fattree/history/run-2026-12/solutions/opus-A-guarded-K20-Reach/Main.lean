import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Dyn
import experiments.fattree.runs.trial.Update

/-!
# Every router eventually selects a route for the destination, from the checks

For any network that passes `allChecks` (for lists `U`, distances `dist` from the origin `o`,
all at most `D`), the requirement `Reach.Requirement` is eventually stable:

1. *Invariant.* Every router only ever holds routes for the destination among its list `U`.
2. *Stages.* At stage `m`, every router keeps its list, holds its connected routes (`Conn`), and
   if its distance is below `m` selects a route for the destination that it keeps for export
   (`Has`). Stage `m + 1` follows from stage `m` after one more update of each router
   (`stage_update`), so under a fair schedule each stage holds from some time on.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model

variable {N : Network} {U : Nat → Array Route} {dist : Nat → Nat} {o D : Nat}

theorem stepCheck_of (h : allChecks N U dist o D = true) : N.stepCheck = true := by
  simp only [allChecks, Bool.and_eq_true] at h
  exact h.1

theorem router_of (h : allChecks N U dist o D = true) (i : Fin N.size) :
    routerB N U dist o D i N.routers[i] = true := by
  simp only [allChecks, Bool.and_eq_true, Array.all_eq_true] at h
  have := h.2 i (by simp)
  simpa using this

theorem states_lt (Y : Fin N.size → RouterState) {n : Nat} (hn : n < N.size) :
    N.states Y n = Y ⟨n, hn⟩ := by
  unfold Network.states; rw [dif_pos hn]

theorem states_keeps (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) :
    ∀ n, KeepsBlock blk (U n) (N.states Y n) := by
  intro n
  by_cases hn : n < N.size
  · rw [states_lt Y hn]; exact hY _
  · unfold Network.states; rw [dif_neg hn]; exact keepsBlock_empty

theorem index_of (h : allChecks N U dist o D = true) (i : Fin N.size) :
    N.routers[i].index = i := by
  have h := router_of h i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

theorem states_index (h : allChecks N U dist o D = true) (Y : Fin N.size → RouterState)
    (i : Fin N.size) : N.states Y N.routers[i].index = Y i := by
  rw [index_of h, states_lt Y i.isLt]

variable (N U dist) in
/-- The facts of stage `m` about router `k` in state `x`. -/
def Stage (m : Nat) (k : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U k) x ∧ Conn N.routers[k] x ∧ (dist k + 1 ≤ m → Has N.routers[k] x)

theorem keeps_update (h : allChecks N U dist o D = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N i x) (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) :
    KeepsBlock blk (U i) (N.system.update i Y x) := by
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok N (stepCheck_of h) i Y #[] (by simp)
  rw [heq]
  have hr := router_of h i
  simp only [routerB, Bool.and_eq_true] at hr
  have := keeps_step hst hr.1.2 (states_keeps Y hY)
  rwa [index_of h] at this

theorem stage0_update (h : allChecks N U dist o D = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N i x) (hY : ∀ k : Fin N.size, KeepsBlock blk (U k) (Y k)) :
    Stage N U dist 0 i (N.system.update i Y x) := by
  refine ⟨keeps_update h i Y x hx hY, ?_, fun h' => by omega⟩
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok N (stepCheck_of h) i Y #[] (by simp)
  rw [heq]
  exact conn_step hst

theorem stage_update (h : allChecks N U dist o D = true) (m : Nat) (i : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Quiet N i x)
    (hY : ∀ k, Stage N U dist m k (Y k)) :
    Stage N U dist (m + 1) i (N.system.update i Y x) := by
  refine ⟨keeps_update h i Y x hx (fun k => (hY k).1), ?_, fun hd => ?_⟩
  · subst hx
    obtain ⟨st, hst, heq⟩ := update_ok N (stepCheck_of h) i Y #[] (by simp)
    rw [heq]
    exact conn_step hst
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok N (stepCheck_of h) i Y #[] (by simp)
  rw [heq]
  have hr := router_of h i
  simp only [routerB, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmp⟩, hc⟩, hrest⟩ := hr
  have hInv := states_keeps Y fun k => (hY k).1
  have hidx := index_of h i
  have hconn : Conn N.routers[i] (N.states Y N.routers[i].index) := by
    rw [states_index h]; exact (hY i).2.1
  split at hrest
  · exact has_step_origin hst hc hInv (by rw [hidx]; exact hrest) hconn
  · simp only [Bool.and_eq_true, Array.any_eq_true'] at hrest
    obtain ⟨⟨hbase, hnr⟩, l, hl, hdl, hlink⟩ := hrest
    split at hmp
    case h_2 => cases hmp
    rename_i p hp
    simp only [Bool.not_eq_true'] at hmp
    refine has_step hst hc hInv hp hmp hbase (by rw [hidx]; exact hnr) hconn hl hlink ?_
    intro k hk
    have hlt : l.sender < N.size := by
      rcases Nat.lt_or_ge l.sender N.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hk; cases hk
    have hk' : N.routers[l.sender] = k := by
      rw [Array.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
    have hs : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := by
      exact states_lt (N := N) Y hlt
    rw [hs, ← hk']
    simp only [beq_iff_eq] at hdl
    exact (hY ⟨l.sender, hlt⟩).2.2 (by simp only at hdl ⊢; omega)

/-- **Reach, from the checks.** -/
theorem reach_of_checks (h : allChecks N U dist o D = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) := by
  intro ψ hψ env henv
  have hinv : ∀ t (k : Fin N.size), KeepsBlock blk (U k) (N.system.run ψ env N.init t k) :=
    N.system.run_invariant_adm (FatTree.Quiet N) (fun k x => KeepsBlock blk (U k) x)
      N.init (fun _ => keepsBlock_empty) (fun i Y x hx hY => keeps_update h i Y x hx hY)
      ψ env henv
  have h0 : ∃ T, ∀ t, T ≤ t → ∀ k, Stage N U dist 0 k (N.system.run ψ env N.init t k) :=
    eventually_update_all N.system hψ henv
      (fun k x => KeepsBlock blk (U k) x) (Stage N U dist 0)
      ⟨0, fun t _ k => hinv t k⟩ (fun i Y x hx hY => stage0_update h i Y x hx hY)
  have hstage : ∀ m, ∃ T, ∀ t, T ≤ t → ∀ k,
      Stage N U dist m k (N.system.run ψ env N.init t k) := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      exact eventually_update_all N.system hψ henv (Stage N U dist m) (Stage N U dist (m + 1)) ih
        (fun i Y x hx hY => stage_update h m i Y x hx hY)
  obtain ⟨T, hT⟩ := hstage (D + 1)
  refine ⟨T, fun t ht i => ?_⟩
  have hd : dist i ≤ D := by
    have h' := router_of h i
    simp only [routerB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.1.1.1.2
  obtain ⟨r, hr, hrd, _⟩ := (hT t ht i).2.2 (by omega)
  exact ⟨r, hr, hrd⟩

end Trial
