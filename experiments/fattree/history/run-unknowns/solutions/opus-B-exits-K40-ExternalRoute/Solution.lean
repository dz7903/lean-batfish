import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Checks

/-!
# Every edge router reaches an external prefix (40 pods): the proof

The property is concluded from a converges-before graph (`FatTree.Exits.K40.Sol.graph`, a
`SystemCBGraph` of the network) by `SystemCBGraph.eventuallyStable` (`Sol.stable_of`). See
`NOTES.md` for the structure of the proof.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  obtain ⟨S', hS', hmem⟩ := Sol.tenant_cases S hS hne h2
  have hall : Sol.allOk network S = true := by
    rw [Sol.allOk_congr network hmem]
    exact List.all_eq_true.mp Sol.all_ok S' hS'
  exact Sol.stable_of Sol.net_ok hp hall fun v Y x hx =>
    Sol.step_succeeds Sol.net_ok Sol.steps_ok v Y x hx

end FatTree.Exits.K40
