import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOrigin
import experiments.fattree.runs.trial.Final

/-!
# R for the fat tree with 12 pods, policy `open`

The proof is a converges-before graph (`Trial.G`, a `SystemCBGraph`) whose invariant keeps the
routes for `dst` within symbolic interfaces (`KeepsBlockP` with `Trial.Iface`), with every
condition about the routes a link carries proved by the SMT solver (`Trial.linksOk`, by
`link_classes`; `Trial.origKeep` and `Trial.origDeliver`, by `route_vc`). See `NOTES.md`.
-/

namespace FatTree.Open.K12

open LeanBatfish LeanBatfish.Model

theorem reach :
    network.system.EventuallyStable (Open network) network.init
      (ReachOrigin.Requirement network) :=
  Trial.reach

end FatTree.Open.K12
