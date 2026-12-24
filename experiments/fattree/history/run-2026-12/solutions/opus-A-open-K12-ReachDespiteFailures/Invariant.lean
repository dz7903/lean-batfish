import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Safety

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable {N : Network} (U : Nat → Array Route)

/-- What every router's state satisfies at every time. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i.val) x ∧ ∃ rs, x.main = mainRib rs

theorem open_nh {i : Fin N.size} {x : Input} (h : FatTree.Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, p, c, m, o, h⟩ := h a ha
  rw [h]; rfl

theorem index_eq (hidx : idxOk N = true) (i : Fin N.size) : N.routers[i].index = i.val := by
  have := allFin_spec hidx i
  simpa using this

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ k, Inv U k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  by_cases h : k < N.size
  · rw [dite_eq_left_of_eq_true (eq_true h)]; exact (hY _).1
  · rw [dite_eq_right_of_eq_false (eq_false h)]; exact keepsBlock_empty

theorem rejects (hwan : N.routers.all wanB = true) (i : Fin N.size) :
    RejectsExternal blk N.routers[i] := by
  have hw : wanB N.routers[i] = true := by
    simp only [Array.all_eq_true'] at hwan
    exact hwan _ (Array.getElem_mem _)
  intro e he x y hx himp
  unfold wanB at hw
  simp only [Array.all_eq_true'] at hw
  have hw := hw e he
  split at hw
  · rename_i pol hpol
    have hxn : x.network = FatTree.dst := by
      have : blk x.network = true := hx
      simpa [blk] using this
    rw [← hxn] at hw
    exact importRoute_reject hpol hw himp
  · cases hw

theorem update_inv (hstep : N.stepCheck = true)
    (hblock : N.routers.all (fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r) = true)
    (hidx : idxOk N = true) (hwan : N.routers.all wanB = true)
    (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : FatTree.Open N i x) (hY : ∀ k, Inv U k (Y k)) :
    Inv U i (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y x (open_nh hx)
  rw [heq]
  have hc : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
    simp only [Array.all_eq_true'] at hblock
    exact hblock _ (Array.getElem_mem _)
  have hi := index_eq hidx i
  refine ⟨?_, ?_⟩
  · have := step_block' hst hc (by rw [hi]; exact states_keeps U hY i.val) (rejects hwan i)
      (fun l _ => states_keeps U hY l.sender) (fun l _ => states_keeps U hY l.sender)
      (fun l _ => states_keeps U hY l.sender)
    rw [hi] at this
    exact this
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    exact ⟨_, hmain⟩

theorem inv_init (i : Fin N.size) : Inv U i (N.init i) :=
  ⟨keepsBlock_empty, #[], rfl⟩

theorem inv_run (hstep : N.stepCheck = true)
    (hblock : N.routers.all (fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r) = true)
    (hidx : idxOk N = true) (hwan : N.routers.all wanB = true)
    (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, FatTree.Open N i (env t i)) :
    ∀ t i, Inv U i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (FatTree.Open N) (Inv U) N.init (inv_init U)
    (fun i Y x hx hY => update_inv U hstep hblock hidx hwan i Y x hx hY) ψ env henv

end

end FatTree.Open.K12.Sol
