import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Model
import experiments.fattree.runs.trial.Input

/-!
# The invariant: what each router holds for the destination is among `U`

Every router's routes for the destination are among `U` (`KeepsBlock`), and all its routes are
usable for forwarding (`AllFwd`). The WAN may announce anything, but the cores' import policy
rejects every route for the destination, so leaving those announcements out of a core's input
does not change its update (`update_filt`), and the update keeps the invariant (`inv_update`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := blk_iff

theorem getD_eq (v : Fin N.size) : N.routers.getD v.val default = N.routers[v] := by
  simp [Array.getD, v.isLt]

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  have := List.all_eq_true.mp index_ok i (List.mem_finRange i)
  simpa using this

theorem all_routers {p : Router → Bool} (h : N.routers.all p = true) (i : Fin N.size) :
    p N.routers[i] = true :=
  Array.all_eq_true'.mp h _ (Array.getElem_mem _)

theorem states_index (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y N.routers[i].index = Y i := by
  have h := index_eq i
  unfold Network.states
  rw [dif_pos (by rw [h]; exact i.isLt)]
  congr 1
  exact Fin.ext h

/-- The invariant of a router. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin N.size) : Inv v {} := ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  by_cases h : k < N.size
  · rw [dif_pos h]; exact (hY _).1
  · rw [dif_neg h]; exact keepsBlock_empty

theorem states_fwd {Y : Fin N.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  by_cases h : k < N.size
  · rw [dif_pos h]; exact (hY _).2
  · rw [dif_neg h]; exact allFwd_empty

/-! ## Announcements from the WAN -/

theorem open_nh {v : Fin N.size} {x : Input} (hx : Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {v : Fin N.size} {x : Input} (hx : Open N v x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx a ha
  rw [h]; rfl

/-- The input without the announcements for the destination. -/
def filt (x : Input) : Input := x.filter fun a => !blk a.2.network

theorem update_filt (v : Fin N.size) (Y : Fin N.size → RouterState) {x : Input} (hx : Open N v x) :
    N.system.update v Y x = N.system.update v Y (filt x) := by
  show N.routers[v].update N.routers (N.states Y) x =
    N.routers[v].update N.routers (N.states Y) (filt x)
  apply InputFilter.step_filter
  intro a ha hpa
  have hb : a.2.network = FatTree.dst := blk_iff.mp (by simpa using hpa)
  obtain ⟨ip, y⟩ := a
  unfold InputFilter.external
  simp only []
  split
  · rfl
  · rename_i _ s hs
    have hmem := Array.mem_of_find?_eq_some hs
    have hw := Array.all_eq_true'.mp (all_routers wan_ok v) _ hmem
    simp only [] at hw
    rw [← hb] at hw
    have hnh := open_nh hx (ip, y) (Array.mem_toList_iff.mp ha)
    rw [Wan.importRoute_none hw hnh]
    rfl

theorem filt_nh {v : Fin N.size} {x : Input} (hx : Open N v x) :
    ∀ a ∈ filt x, a.2.nextHopIp?.isSome = true :=
  fun a ha => open_nh hx a (Array.mem_filter.mp ha).1

theorem filt_fwd {v : Fin N.size} {x : Input} (hx : Open N v x) : ∀ a ∈ filt x, Fwd a.2 :=
  fun a ha => open_fwd hx a (Array.mem_filter.mp ha).1

theorem filt_block {x : Input} : ∀ a ∈ filt x, InBlock blk a.2 → a.2 ∈ menu0 0 a.1 := by
  intro a ha hin
  have := (Array.mem_filter.mp ha).2
  rw [hin] at this
  cases this

/-- An update succeeds. -/
theorem update_step (v : Fin N.size) (Y : Fin N.size → RouterState) {x : Input} (hx : Open N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N stepCheck_ok v Y x (open_nh hx)

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (N.system.update v Y x) := by
  rw [update_filt v Y hx]
  obtain ⟨st, hst, heq⟩ := update_ok N stepCheck_ok v Y (filt x) (filt_nh hx)
  rw [heq]
  refine ⟨?_, step_fwd hst (all_routers fwd_ok v) (states_fwd hY) (filt_fwd hx)⟩
  have hb := step_block hst (all_routers blockCheck_ok v) (by rw [states_index, index_eq]; exact (hY v).1)
    (fun a ha hin => filt_block a ha hin) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rwa [index_eq] at hb

end FatTree.Open.K4.Sol
