import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main

/-!
# R. Every router reaches the destination (20 pods, policy `plain`)

The proof is in `Main.lean`: every update keeps an invariant on the routes for the
destination (`Pre`); once every router has updated, its link next hops resolve (`Res`); and,
by induction on the distance `d ≤ 4` to `edge0_0`, the routers at distance `d` eventually
always select a route for the destination whose AS path has length `d` (`Stage`).
-/

namespace FatTree.Plain.K20

open LeanBatfish LeanBatfish.Model

open Proof in
theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) := by
  intro ψ hfair env henv
  have hpre := pre_always ψ env henv
  have hupdEnv : ∀ (i : Fin network.size) (Y : Fin network.size → RouterState) x,
      Quiet network i x → network.system.update i Y x = network.system.update i Y #[] := by
    intro i Y x hx
    unfold Quiet at hx
    rw [hx]
  -- Every router updates: its next hops resolve.
  have hR : ∃ T, ∀ t, T ≤ t → ∀ i : Fin network.size,
      Res i (network.system.run ψ env network.init t i) :=
    eventually_step network.system hfair henv network.init
      (P := fun k x => Pre k x) ⟨0, fun t _ k => hpre t k⟩
      (fun i Y x hx hY => by rw [hupdEnv i Y x hx]; exact res_update i Y hY)
  -- The stages, by induction on the distance.
  let Q : Nat → Fin network.size → RouterState → Prop := fun d k x =>
    Res k x ∧ ∀ d', d' ≤ d → Stage d' k x
  have hstep : ∀ d, (∃ T, ∀ t, T ≤ t → ∀ i, Q d i (network.system.run ψ env network.init t i)) →
      ∃ T, ∀ t, T ≤ t → ∀ i, Q (d + 1) i (network.system.run ψ env network.init t i) := by
    intro d ⟨T, hT⟩
    refine eventually_step network.system hfair henv network.init
      (P := fun k x => Pre k x ∧ Q d k x) ⟨T, fun t ht k => ⟨hpre t k, hT t ht k⟩⟩ ?_
    intro i Y x hx hY
    rw [hupdEnv i Y x hx]
    refine ⟨res_update i Y fun k => (hY k).1, fun d' hd' => ?_⟩
    cases d' with
    | zero => exact stage0_update i Y (fun k => (hY k).1) (fun k => (hY k).2.1)
    | succ d' =>
      exact stageS_update d' i Y (fun k => (hY k).1) (fun k => (hY k).2.1)
        (fun k => (hY k).2.2 d' (by omega))
  have h0 : ∃ T, ∀ t, T ≤ t → ∀ i, Q 0 i (network.system.run ψ env network.init t i) := by
    obtain ⟨T, hT⟩ := hR
    refine eventually_step network.system hfair henv network.init
      (P := fun k x => Pre k x ∧ Res k x) ⟨T, fun t ht k => ⟨hpre t k, hT t ht k⟩⟩ ?_
    intro i Y x hx hY
    rw [hupdEnv i Y x hx]
    refine ⟨res_update i Y fun k => (hY k).1, fun d' hd' => ?_⟩
    have : d' = 0 := by omega
    subst this
    exact stage0_update i Y (fun k => (hY k).1) (fun k => (hY k).2)
  obtain ⟨T, hT⟩ := hstep 3 (hstep 2 (hstep 1 (hstep 0 h0)))
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨p, _, hf⟩ := routerFacts i _ (router_some i)
  obtain ⟨⟨y, hy, hyD⟩, _⟩ := (hT t ht i).2 (dist i) hf.dist_le rfl
  exact ⟨y, hy, hyD⟩

end FatTree.Plain.K20
