import experiments.fattree.runs.trial.Defs

/-!
# Safety: every router keeps its routes for the destination among `U`, at all times
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem blockCheck_ok : blockCheck = true := by native_decide
theorem indexCheck_ok : indexCheck = true := by native_decide
theorem vfCheck_ok : vfCheck = true := by native_decide

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have h := indexCheck_ok
  simp only [indexCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h i.val i.isLt
  simpa [getElem!_pos network.routers i.val i.isLt] using this

theorem blockCheck_at (i : Fin network.size) :
    network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i] = true := by
  have h := blockCheck_ok
  simp only [blockCheck, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

/-- The per-router invariant. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x

theorem inv_states (Y : Fin network.size → RouterState) (hY : ∀ k, Inv k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlock_empty

theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : x = #[]) (hY : ∀ k, Inv k (Y k)) : Inv i (network.system.update i Y x) := by
  subst hx
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [heq]
  have hidx := index_eq i
  have := step_block (U := U) (menu := fun _ _ => #[]) hst (blockCheck_at i)
    (by rw [hidx]; exact inv_states Y hY _) (by simp)
    (fun l _ => inv_states Y hY _) (fun l _ => inv_states Y hY _) (fun l _ => inv_states Y hY _)
  rw [hidx] at this
  exact this

theorem inv_run (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t i, Inv i (network.system.run ψ env network.init t i) :=
  network.system.run_invariant_adm (Quiet network) Inv network.init
    (fun _ => keepsBlock_empty) (fun i Y x hx hY => inv_update i Y x hx hY) ψ env henv

theorem upDown_of (l : List Nat) (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of (i : Fin network.size) (x : RouterState) (hx : Inv i x) (r : Route)
    (hr : FatTree.Selects x r) : FatTree.ValleyFree network i r := by
  have hin : r ∈ U i.val := by
    have := hx.1 r (by simp [hr.1])
    exact this (by show blk r.network = true; simp [blk, hr.2])
  have h := vfCheck_ok
  simp only [vfCheck, List.all_eq_true, List.mem_range] at h
  have h := h i.val i.isLt
  simp only [i.isLt, dite_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h r hin with h | h
  · simp [blk, hr.2] at h
  · unfold vfB at h
    split at h
    · exact ⟨_, ‹_›, upDown_of _ h⟩
    · cases h

end FatTree.Irregular.K4.Trial
