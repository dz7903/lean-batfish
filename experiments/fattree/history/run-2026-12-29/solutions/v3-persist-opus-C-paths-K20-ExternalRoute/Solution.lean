import Crush.Frontend.Tactic
import experiments.fattree.spec.paths.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Main

/-!
# Every edge router reaches an external prefix (20 pods)

The proof is a `ReachSpec` (`LeanBatfishLib.Smt.Reach`): interfaces by tier and class
(`Defs`), the conditions of every link proved by the solver (`Links`), and the conclusion through
`ReachSpec.eventuallyStable` (`Main`).
-/

namespace FatTree.Paths.K20

open LeanBatfish LeanBatfish.Model

theorem external_route (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) :=
  Sol.main Sol.table_ok p hp t h1 h8

end FatTree.Paths.K20
