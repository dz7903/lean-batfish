import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.LinksAll
import experiments.fattree.runs.trial.CB

/-!
# V. Every router reaches the destination along a valley-free path (12 pods, policy `guarded`)

A converges-before graph (`Trial.graph`, a `SystemCBGraph`) whose invariant keeps every
router's routes for the destination within a symbolic interface (`KeepsBlockP` with `Trial.P`),
the links' verification conditions proved by the SMT solver (`Trial.links_vc`, by
`link_classes`). See `NOTES.md`.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (ValleyFree.Requirement network) :=
  Trial.valley_free_of Trial.links_vc

end FatTree.Guarded.K12
