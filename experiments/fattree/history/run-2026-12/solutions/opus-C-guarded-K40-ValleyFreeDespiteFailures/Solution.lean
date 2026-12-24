import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Final

/-!
# VF for the fat tree with 40 pods, policy `guarded`

The proof is a converges-before graph (`VF40.graph`, in `Final`): a `SystemCBGraph` of the
network whose invariant keeps every router within a symbolic interface (`KeepsBlockP` with
predicates on the rendering of AS paths and on communities, `Defs`), whose link conditions are
proved by the SMT solver for all links (`Keep`, `Deliver`, by `link_classes`), and whose
targets, the selections of the edge routers, end 20 link-disjoint chains each
(`eventuallyStable_chains`), so that any 19 failed links leave one.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  VF40.main rfl F hF hk

end FatTree.Guarded.K40
