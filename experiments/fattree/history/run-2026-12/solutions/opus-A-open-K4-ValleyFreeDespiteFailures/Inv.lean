import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Block

/-!
# What holds at every time: every router keeps the destination's routes within `U`, and
every route is usable for forwarding. Hence every selected route is valley-free.
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning LeanBatfish.Policy FatTree

abbrev S := N.system

/-- The invariant of router `i`. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x ∧ AllFwd x

theorem states_lt (Y : S.States) {k : Nat} (h : k < N.size) : N.states Y k = Y ⟨k, h⟩ := by
  exact dif_pos h

theorem keeps_states {Y : S.States} (hY : ∀ k, Inv k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  by_cases h : k < N.size
  · rw [states_lt Y h]; exact (hY ⟨k, h⟩).1
  · have : N.states Y k = {} := dif_neg h
    rw [this]; exact keepsBlock_empty

theorem fwd_states {Y : S.States} (hY : ∀ k, Inv k (Y k)) (k : Nat) : AllFwd (N.states Y k) := by
  by_cases h : k < N.size
  · rw [states_lt Y h]; exact (hY ⟨k, h⟩).2
  · have : N.states Y k = {} := dif_neg h
    rw [this]
    simp [AllFwd, RouterState.routes, Every]

theorem open_nextHop {i : Fin N.size} {x : Input} (hx : Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {i : Fin N.size} {x : Input} (hx : Open N i x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

/-- What a router imports from the WAN is never for the destination. -/
theorem extFits (i : Fin N.size) (x : Input) : ExtFits blk (U i.val) N.routers[i] x := by
  intro a _ e he z hz hzin
  exfalso
  have hmem := Array.mem_of_find?_eq_some he
  obtain ⟨pol, hpol, hc⟩ := wan_ok i hmem
  have hnet : a.2.network = dst := by
    have := (importRoute_network hz).1
    have hb : z.network = dst := by simpa [InBlock, blk] using hzin
    rw [← this, hb]
  rw [← hnet] at hc
  exact importRoute_firstDenies hpol hc hz

/-- An update is the result of the router's step. -/
theorem update_step (i : Fin N.size) (Y : S.States) {x : Input} (hx : Open N i x) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ S.update i Y x = st :=
  update_ok N stepCheck_ok i Y x (open_nextHop hx)

theorem inv_step (i : Fin N.size) (Y : S.States) {x : Input} (hY : ∀ k, Inv k (Y k))
    (hx : Open N i x) {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) x = .ok st) :
    Inv i st := by
  have hidx := idx i
  constructor
  · have := step_block hst (block_ok i) (by rw [hidx]; exact keeps_states hY _)
      (by rw [hidx]; exact extFits i x)
      (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
    rw [hidx] at this
    exact this
  · exact step_fwd hst (fwd_ok i) (fwd_states hY) (open_fwd hx)

theorem inv_update (i : Fin N.size) (Y : S.States) (x : Input) (hx : Open N i x)
    (hY : ∀ k, Inv k (Y k)) : Inv i (S.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_step i Y hx
  rw [hupd]
  exact inv_step i Y hY hx hst

theorem inv_run (ψ : Schedule N.size) (env : S.Env) (henv : ∀ t i, Open N i (env t i)) :
    ∀ t i, Inv i (S.run ψ env N.init t i) :=
  S.run_invariant_adm (Open N) Inv N.init
    (fun _ => ⟨keepsBlock_empty, by simp [Network.init, AllFwd, RouterState.routes, Every]⟩)
    (fun i Y x hx hY => inv_update i Y x hx hY) ψ env henv

/-! ## Valley-free routes -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin N.size} {r : Route} (h : vfB i r = true) : ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem valleyFree_inv {i : Fin N.size} {x : RouterState} (hx : Inv i x) {r : Route}
    (hr : Selects x r) : ValleyFree N i r := by
  have hb : blk r.network = true := by simp [blk, hr.2]
  have hU : r ∈ U i.val := (Every.ofKeeps hx.1).2.2.1 r hr.1 hb
  exact valleyFree_of (vf_ok i hU hb)

end FatTree.Open.K4.Trial
