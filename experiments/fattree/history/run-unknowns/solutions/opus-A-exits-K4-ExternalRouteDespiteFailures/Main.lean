import experiments.fattree.runs.trial.Run
import experiments.fattree.runs.trial.StepOk2

/-!
# The run of the fat tree: safety at every time, routes at the edges from some time on
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy

set_option linter.unusedSimpArgs false

/-- Inputs made of announcements. -/
def AnnInput (x : Input) : Prop :=
  ∀ a ∈ x, ∃ network asPath communities med origin,
    a.2 = FatTree.announcement a.1 network asPath communities med origin

/-- **Updates succeed** on inputs made of announcements (`step_ok_fat`; the library's
`update_ok` does not apply to this network, see NOTES.md). -/
theorem step_ok_net (i : Fin network.size) (X : Nat → RouterState) (x : Input) (hx : AnnInput x) :
    ∃ st, network.routers[i].step network.routers X x = .ok st := by
  refine step_ok_fat i X x fun a ha => ?_
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem update_of_step {i : Fin network.size} {Y : network.system.States} {x : Input}
    {st : RouterState} (h : network.routers[i].step network.routers (network.states Y) x = .ok st) :
    network.system.update i Y x = st := by
  show network.routers[i].update network.routers (network.states Y) x = st
  unfold Router.update; rw [h]

/-- The invariant of every router at every time. -/
def Always (p : Prefix) (S : List Nat) (i : Fin network.size) (x : RouterState) : Prop :=
  Inv p S i x ∧ AllFwd x

theorem always_run {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
    {W : List (Fin network.size)} (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Announced network p S W i (env t i)) :
    ∀ t i, Always p S i (network.system.run ψ env network.init t i) := by
  apply System.run_invariant_adm network.system (Announced network p S W) (Always p S)
  · intro i; exact ⟨inv_empty p S i, by simp [AllFwd, RouterState.routes, Every, Network.init]⟩
  · intro i Y x hx hY
    refine ⟨inv_update hp hS i Y x hx fun k => (hY k).1, ?_⟩
    obtain ⟨st, hst⟩ := step_ok_net i (network.states Y) x hx.1
    rw [update_of_step hst]
    refine step_fwd hst (routerFacts i).fwd (fun k => ?_) (fun a ha => ?_)
    · by_cases hk : k < network.size
      · rw [states_eq Y k hk]; exact (hY _).2
      · simp [Network.states, hk, AllFwd, RouterState.routes, Every]
    · obtain ⟨_, _, _, _, _, h⟩ := hx.1 a ha
      rw [h]; rfl
  · exact henv

theorem isCore_of {c : Fin network.size} (h : tierOf c = 2) : IsCore network c := by
  unfold tierOf at h; unfold IsCore
  cases ht : FatTree.tier (hostOf network c) with
  | none => rw [ht] at h; simp at h
  | some v => rw [ht] at h; simp at h; rw [h]

section
variable {p : Prefix} (hp : External p) {S : List Nat} (hS : S ∈ allS)
  {W : List (Fin network.size)} {ψ : Schedule network.size} (hlive : ∀ i, ψ.Live i)
  {env : network.system.Env} (henv : ∀ t i, Announced network p S W i (env t i))
include hp hS hlive henv

theorem wf_eventually (i : Fin network.size) :
    ∃ T, ∀ t, T ≤ t → WF i (network.system.run ψ env network.init t i) := by
  apply eventually_of_updates network.system ψ env network.init i (hlive i) (WF i) 0
  intro t _ hact
  rw [run_active network.system ψ env network.init t i hact]
  obtain ⟨st, hst⟩ := step_ok_net i (network.states fun k =>
    network.system.run ψ env network.init (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    (henv (t + 1) i).1
  rw [update_of_step hst]
  exact wf_step hst

theorem core_eventually (c : Fin network.size) (hcore : tierOf c = 2) (hcW : c ∉ W)
    (hfresh : ψ.Fresh c c) :
    ∃ T, ∀ t, T ≤ t → ∃ r ∈ (network.system.run ψ env network.init t c).bgpBest, r.network = p := by
  obtain ⟨Tw, hTw⟩ := wf_eventually hp hS hlive henv c
  obtain ⟨t', ht'⟩ := hfresh Tw
  apply eventually_of_updates network.system ψ env network.init c (hlive c)
    (fun x : RouterState => ∃ r ∈ x.bgpBest, r.network = p) t'
  intro t ht hact
  rw [run_active network.system ψ env network.init t c hact]
  obtain ⟨st, hst⟩ := step_ok_net c (network.states fun k =>
    network.system.run ψ env network.init (ψ.dataTime (t + 1) c k) k) (env (t + 1) c)
    (henv (t + 1) c).1
  rw [update_of_step hst]
  have hd := ht' (t + 1) (by omega)
  exact live_core hp hS hcore hst (henv (t + 1) c)
    ((henv (t + 1) c).2.2 (isCore_of hcore) hcW) (hTw _ hd)
    (fun y hy => ((always_run hp hS ψ env henv _ c).2.tables).1 y hy)

theorem link_eventually (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hk : l.sender < network.size) {a0 : Bits}
    (hopen : crossing S i ⟨l.sender, hk⟩ l = some (some a0))
    (hfi : ψ.Fresh i i) (hfk : ψ.Fresh i ⟨l.sender, hk⟩)
    (hev : ∃ T, ∀ t, T ≤ t →
      ∃ r ∈ (network.system.run ψ env network.init t ⟨l.sender, hk⟩).bgpBest, r.network = p) :
    ∃ T, ∀ t, T ≤ t → ∃ r ∈ (network.system.run ψ env network.init t i).bgpBest, r.network = p := by
  obtain ⟨Twi, hTwi⟩ := wf_eventually hp hS hlive henv i
  obtain ⟨Twk, hTwk⟩ := wf_eventually hp hS hlive henv ⟨l.sender, hk⟩
  obtain ⟨Tq, hTq⟩ := hev
  obtain ⟨t1, ht1⟩ := hfi Twi
  obtain ⟨t2, ht2⟩ := hfk (max Twk Tq)
  apply eventually_of_updates network.system ψ env network.init i (hlive i)
    (fun x : RouterState => ∃ r ∈ x.bgpBest, r.network = p) (max t1 t2)
  intro t ht hact
  rw [run_active network.system ψ env network.init t i hact]
  obtain ⟨st, hst⟩ := step_ok_net i (network.states fun k =>
    network.system.run ψ env network.init (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    (henv (t + 1) i).1
  rw [update_of_step hst]
  have hd1 := ht1 (t + 1) (by omega)
  have hd2 := ht2 (t + 1) (by omega)
  exact live_link hp hS hl hk hopen hst
    (always_run hp hS ψ env henv _ _).1 (hTwk _ (by omega)) (hTq _ (by omega)) (hTwi _ hd1)
    (fun y hy => ((always_run hp hS ψ env henv _ i).2.tables).1 y hy)

end

end FatTree.Exits.K4.Trial
