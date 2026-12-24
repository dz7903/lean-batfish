import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.BlockWan

/-!
# Safety: every router holds, for the destination, only routes of `U`

Hence every route a router selects for the destination was originated by `edge0_0`.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {N : Network} {U : Nat → Array Route}
  (hstep : N.stepCheck = true) (hidx : ∀ i : Fin N.size, N.routers[i].index = i.val)
  (hblock : N.routers.all (N.blockRouterCheck dstB U (fun _ _ => #[])) = true)
  (hwan : N.routers.all (fun r => r.externalPeers.all fun e => wanOk r.config e.2 FatTree.dst) = true)


def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" || match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  unfold FromOrigin
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

theorem input_nh {i : Fin N.size} {x : Input} (hx : Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]
  rfl

theorem router_mem (i : Fin N.size) : N.routers[i] ∈ N.routers :=
  Array.getElem_mem _

theorem keeps_states {Y : Fin N.size → RouterState}
    (hY : ∀ k : Fin N.size, KeepsBlock dstB (U k.val) (Y k)) :
    ∀ k : Nat, KeepsBlock dstB (U k) (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

include hwan in
/-- What a router imports from the WAN is never for the destination. -/
theorem wan_import {i : Fin N.size} {a : Ip × Route} {e : Ip × Bgp.Session}
    (he : e ∈ N.routers[i].externalPeers) {z : Route}
    (hz : Bgp.importRoute N.routers[i].config e.2 a.2 = .ok (some z)) : ¬ InBlock dstB z := by
  intro hzin
  have hnet : z.network = a.2.network := (Reasoning.importRoute_network hz).1
  have hw := hwan
  simp only [Array.all_eq_true'] at hw
  have hw' := hw _ (router_mem i) e he
  have hd : a.2.network = FatTree.dst := by
    rw [← hnet]; simpa [InBlock, dstB] using hzin
  rw [← hd] at hw'
  exact importRoute_of_wanOk hw' hz

include hstep hidx hblock hwan in
/-- **An update keeps the routers' routes for the destination in `U`.** -/
theorem keeps_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Open N i x) (hY : ∀ k : Fin N.size, KeepsBlock dstB (U k.val) (Y k)) :
    KeepsBlock dstB (U i.val) (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y x (input_nh hx)
  rw [heq]
  have hc : N.blockRouterCheck dstB U (fun _ _ => #[]) N.routers[i] = true := by
    have := hblock
    simp only [Array.all_eq_true'] at this
    exact this _ (router_mem i)
  have hs := keeps_states hY
  have := step_blockW hst hc (hs _) (fun a _ e he z hz => wan_import hwan he hz)
    (fun l _ => hs _) (fun l _ => hs _) (fun l _ => hs _)
  rwa [hidx i] at this

include hstep hidx hblock hwan in
/-- At every time, every router's routes for the destination are in `U`. -/
theorem keeps_always (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Open N i (env t i)) :
    ∀ t (i : Fin N.size), KeepsBlock dstB (U i.val) (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Open N) (fun i x => KeepsBlock dstB (U i.val) x)
    N.init (fun _ => keepsBlock_empty) (fun i Y x hx hY => keeps_update hstep hidx hblock hwan i Y x hx hY) ψ env henv

end FatTree.Open.K20.Trial
