import experiments.fattree.runs.trial.Basic

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

theorem announced_nh {i : Fin network.size} {x : Input} (hx : Announced network p t i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, cs, med, o, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem announced_fwd {i : Fin network.size} {x : Input} (hx : Announced network p t i x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, path, cs, med, o, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem fwdCheck : network.routers.all fwdRouterB = true := by native_decide

theorem fwdRouter (i : Fin network.size) : fwdRouterB network.routers[i] = true := by
  have := fwdCheck
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem states_fwd {Y : Fin network.size → RouterState} (hY : ∀ k, AllFwd (Y k)) :
    ∀ k, AllFwd (network.states Y k) := by
  intro k
  unfold Network.states
  by_cases h : k < network.size
  · simp only [h, dite_true]; exact hY _
  · simp only [h, dite_false]; simp [AllFwd, RouterState.routes, Every]

theorem update_step (i : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : Announced network p t i x) :
    ∃ st, network.routers[i].step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st :=
  update_ok network stepCheck i Y x (announced_nh hx)

theorem update_fwd (i : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : Announced network p t i x) (hY : ∀ k, AllFwd (Y k)) :
    AllFwd (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step i Y hx
  rw [heq]
  exact step_fwd hst (fwdRouter i) (states_fwd hY) (announced_fwd hx)

theorem baseCheck : network.routers.all (fun r => r.base.all (!·.nonRouting)) = true := by
  native_decide

theorem base_routing (i : Fin network.size) : ∀ b ∈ network.routers[i].base, b.nonRouting = false := by
  have := baseCheck
  simp only [Array.all_eq_true', Bool.not_eq_true'] at this
  exact this _ (Array.getElem_mem _)

/-- The connected routes of router `i` are in its main RIB. -/
def Conn (i : Fin network.size) (st : RouterState) : Prop :=
  ∃ rs, st.main = mainRib rs ∧ ∀ b ∈ network.routers[i].base,
    ∃ y ∈ mainRib rs, y.network = b.network ∧ y.nonForwarding = false

theorem conn_update (i : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : Announced network p t i x) (hY : ∀ k, AllFwd (Y k)) :
    Conn i (network.system.update i Y x) := by
  have hf := update_fwd i Y hx hY
  obtain ⟨st, hst, heq⟩ := update_step i Y hx
  rw [heq] at hf ⊢
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb => ?_⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network)
    ⟨b, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hb)))), rfl, base_routing i b hb⟩
  refine ⟨y, hy, hyn, ?_⟩
  have := hf.tables.1
  rw [hmain] at this
  exact this y hy

end FatTree.Paths.K4.Trial
