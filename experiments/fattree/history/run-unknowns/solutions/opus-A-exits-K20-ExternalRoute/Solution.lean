import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Facts

/-!
# Every edge router reaches an external prefix (20 pods)

The proof (see `NOTES.md`): `FatTree.Proof.external_route_of` proves the property for any network
that passes the checks `netCheck` and `stepCheckV2`, and `Facts` evaluates the checks on the fat
tree with 20 pods.
-/

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) :=
  FatTree.Proof.external_route_of FatTree.Proof.net_ok FatTree.Proof.step_check p hp S hS hne h2

end FatTree.Exits.K20
