import experiments.fattree.runs.trial.Facts

/-! The invariant: the routes each router holds for the two blocks are among the closures. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blockD (UD v.val) X ∧ KeepsBlock blockC (UC v.val) X

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlock_empty, keepsBlock_empty⟩

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blockD (UD k) (network.states Y k) ∧ KeepsBlock blockC (UC k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, keepsBlock_empty⟩

theorem update_step (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network f_step i Y #[] (by simp)

theorem inv_step {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) {i : Fin network.size}
    {st : RouterState} (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Inv i st := by
  have hidx := f_index i
  refine ⟨?_, ?_⟩
  · have := step_block (menu := menu0) h (f_blockD i) (by rw [hidx]; exact (states_keeps hY _).1)
      (by simp) (fun l _ => (states_keeps hY _).1) (fun l _ => (states_keeps hY _).1)
      (fun l _ => (states_keeps hY _).1)
    rwa [hidx] at this
  · have := step_block (menu := menu0) h (f_blockC i) (by rw [hidx]; exact (states_keeps hY _).2)
      (by simp) (fun l _ => (states_keeps hY _).2) (fun l _ => (states_keeps hY _).2)
      (fun l _ => (states_keeps hY _).2)
    rwa [hidx] at this

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  unfold FatTree.Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  exact inv_step hY hst

/-- A route of a main or BGP RIB in the block is among the closure. -/
theorem memD_main {v : Fin network.size} {X : RouterState} (h : Inv v X) {r : Route}
    (hr : r ∈ X.main) (hb : blockD r.network = true) : r ∈ UD v.val :=
  h.1.1 r (by simp [hr]) hb

theorem memD_best {v : Fin network.size} {X : RouterState} (h : Inv v X) {r : Route}
    (hr : r ∈ X.bgpBest) (hb : blockD r.network = true) : r ∈ UD v.val :=
  h.1.1 r (by simp [hr]) hb

theorem memC_main {v : Fin network.size} {X : RouterState} (h : Inv v X) {r : Route}
    (hr : r ∈ X.main) (hb : blockC r.network = true) : r ∈ UC v.val :=
  h.2.1 r (by simp [hr]) hb

end FatTree.Irregular.K4.Trial
