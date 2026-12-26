import experiments.fattree.runs.trial.Combine

/-!
# Every edge router reaches an external prefix (40 pods)

The proof: a converges-before graph of the network (`Final.G`), whose invariant is
`KeepsBlockP` with interfaces stated on the routes' attributes (`Inv.Iface`), and whose links'
verification conditions are proved by the SMT solver (`Vc*`: `link_classes`; `Wan`: `crush`).
Eventual stability is `SystemCBGraph.eventuallyStable`. See `NOTES.md`.
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) :=
  Sol.external_route_of Sol.tableOk Sol.tableOk2 p hp S hS hne h2

end FatTree.Exits.K40
