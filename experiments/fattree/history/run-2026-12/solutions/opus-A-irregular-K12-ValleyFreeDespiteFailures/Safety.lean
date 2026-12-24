import experiments.fattree.runs.trial.Checks

/-!
# The invariant: every router keeps the destination's routes within `Uf`, and every route is
usable for forwarding
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

attribute [local irreducible] FatTree.Irregular.K12.network

/-- The per-router invariant. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (Uf i.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_of {Q : Nat → RouterState → Prop} (hQ : ∀ n, Q n {}) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Q k.val (Y k)) (n : Nat) : Q n (N.states Y n) := by
  unfold Network.states
  split
  · exact hY ⟨n, ‹_›⟩
  · exact hQ n

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  have h := indexOK_eq
  simp only [indexOK, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const] at h
  exact h i

theorem states_self (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  unfold Network.states
  rw [dif_pos i.isLt]

theorem router_mem (i : Fin N.size) : N.routers[i] ∈ N.routers := Array.getElem_mem _

theorem safety_of (i : Fin N.size) : N.blockRouterCheck blk Uf menu N.routers[i] = true := by
  have h := safetyOK_eq
  simp only [safetyOK, Array.all_eq_true'] at h
  exact h _ (router_mem i)

theorem fwd_of (i : Fin N.size) : fwdRouterB N.routers[i] = true := by
  have h := fwdOK_eq
  simp only [fwdOK, Array.all_eq_true'] at h
  exact h _ (router_mem i)

/-- A successful update keeps the invariant. -/
theorem inv_step (i : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k, Inv k (Y k))
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    Inv i st := by
  have hK : ∀ n, KeepsBlock blk (Uf n) (N.states Y n) :=
    states_of (Q := fun n x => KeepsBlock blk (Uf n) x) (fun _ => keepsBlock_empty) Y
      (fun k => (hY k).1)
  have hF : ∀ n, AllFwd (N.states Y n) :=
    states_of (Q := fun _ x => AllFwd x) (fun _ => allFwd_empty) Y (fun k => (hY k).2)
  refine ⟨?_, ?_⟩
  · have := step_block hst (safety_of i) (hK _) (by simp) (fun l _ => hK _) (fun l _ => hK _)
      (fun l _ => hK _)
    rw [index_eq] at this
    exact this
  · exact step_fwd hst (fwd_of i) hF (by simp)

theorem inv_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N i x) (hY : ∀ k, Inv k (Y k)) : Inv i (N.system.update i Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, hup⟩ := update_ok N stepCheck_eq i Y #[] (by simp)
  rw [hup]
  exact inv_step i Y hY hst

theorem inv_run (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t i, Inv i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Quiet N) Inv N.init
    (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩)
    (fun i Y x hx hY => inv_update i Y x hx hY) ψ env henv

/-! ## Valley-freeness -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin N.size} {r : Route} (h : vfB i r = true) : ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem selects_valleyFree {i : Fin N.size} {x : RouterState} (hx : Inv i x) {r : Route}
    (hr : Selects x r) : ValleyFree N i r := by
  have hin : InBlock blk r := by
    show blk r.network = true
    simp [blk, hr.2]
  have hU : r ∈ Uf i.val := hx.1.1 r (by simp [hr.1]) hin
  have h := vfOK_eq
  simp only [vfOK, List.all_eq_true, Array.all_eq_true', List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h i r hU with h | h
  · rw [hin] at h; cases h
  · exact valleyFree_of h

end FatTree.Irregular.K12.Trial
