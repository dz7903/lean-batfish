import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Temporal

set_option linter.deprecated false

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model FatTree Reasoning Policy

structure Good (N : Network) (U : Nat → Array Route) (root : Nat) (par lvl : Nat → Nat) : Prop where
  step : N.stepCheck = true
  struct : structB N = true
  block : blockB N U = true
  fwd : fwdB N = true
  tree : treeB N U root par lvl = true
  key : keyB N U root = true
  rootc : rootB N U root = true

variable {N : Network} {U : Nat → Array Route} {root : Nat} {par lvl : Nat → Nat}

/-! ## Facts from the checks -/

theorem all_range {f : Nat → Bool} {n : Nat} (h : (List.range n).all f = true) {i : Nat}
    (hi : i < n) : f i = true := by
  simp only [List.all_eq_true, List.mem_range] at h
  exact h i hi

theorem getElem?_fin (i : Fin N.size) : N.routers[i.val]? = some N.routers[i] := by
  simp

structure RouterFacts (N : Network) (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  ospf : N.routers[i].ospfLinks = #[]
  isis : N.routers[i].isisLinks = #[]
  senders : ∀ l ∈ N.routers[i].bgpLinks, l.sender < N.size
  noAddPath : ∀ l ∈ N.routers[i].bgpLinks, l.session.reverse.additionalPaths = false
  fromRib : N.routers[i].config.exportBgpFromBgpRib = true
  bgp : ∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false

theorem facts (h : structB N = true) (i : Fin N.size) : RouterFacts N i := by
  have h := all_range h i.isLt
  simp only [getElem?_fin] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hidx, hospf⟩, hisis⟩, hsend⟩, hrib⟩, hbgp⟩ := h
  refine ⟨hidx, hospf, hisis, fun l hl => (hsend l hl).1, fun l hl => by simpa using (hsend l hl).2, hrib, ?_⟩
  revert hbgp
  cases N.routers[i].bgp with
  | none => simp
  | some p => intro h; exact ⟨p, rfl, by simpa using h⟩

theorem states_fin (Y : N.system.States) (i : Fin N.size) : N.states Y i.val = Y i :=
  dif_pos i.isLt

theorem states_ge (Y : N.system.States) {k : Nat} (hk : ¬ k < N.size) : N.states Y k = {} :=
  dif_neg hk

theorem states_lt (Y : N.system.States) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ :=
  dif_pos hk

theorem update_eq (hc : N.stepCheck = true) (i : Fin N.size) (Y : N.system.States) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N hc i Y #[] (by simp)

/-! ## The invariant -/

def Inv (U : Nat → Array Route) (i : Nat) (y : RouterState) : Prop :=
  KeepsBlock blk (U i) y ∧ AllFwd y

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_init (i : Nat) : Inv U i ({} : RouterState) := ⟨keepsBlock_empty, allFwd_empty⟩

theorem blockCheck_at (h : blockB N U = true) (i : Fin N.size) :
    N.blockRouterCheck blk U menu N.routers[i] = true := by
  simp only [blockB, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem fwdCheck_at (h : fwdB N = true) (i : Fin N.size) : fwdRouterB N.routers[i] = true := by
  simp only [fwdB, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem inv_of_step (hG : Good N U root par lvl) {i : Fin N.size} {Y : N.system.States}
    {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) (hY : ∀ k : Fin N.size, Inv U k (Y k)) :
    Inv U i st := by
  have hf := facts hG.struct i
  refine ⟨?_, ?_⟩
  · have hb := step_block hst (blockCheck_at hG.block i) ?_ (by simp) ?_ ?_ ?_
    · rwa [hf.index] at hb
    · rw [hf.index, states_fin]; exact (hY i).1
    · intro l hl; rw [hf.ospf] at hl; simp at hl
    · intro l hl; rw [hf.isis] at hl; simp at hl
    · intro l hl
      rw [states_lt Y (hf.senders l hl)]
      exact (hY _).1
  · refine step_fwd hst (fwdCheck_at hG.fwd i) (fun k => ?_) (by simp)
    by_cases hk : k < N.size
    · rw [states_lt Y hk]; exact (hY _).2
    · rw [states_ge Y hk]; exact allFwd_empty

theorem inv_step (hG : Good N U root par lvl) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k : Fin N.size, Inv U k (Y k)) : Inv U i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq hG.step i Y
  rw [heq]
  exact inv_of_step hG hst hY

end FatTree.Guarded.K12.Proof
