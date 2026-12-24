import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.K20Facts

/-!
# RF for the fat tree with 20 pods under `guarded`

Every edge router eventually keeps selecting a route for the destination when any 9 links
fail. The proof is a converges-before graph (`FatTree.GuardedProof.graph`, in `CB.lean`) whose
invariant keeps every router's routes for the destination within a symbolic interface
(`KeepsBlockP` with the predicates of `Iface.lean`); the conditions of the links are proved by
the SMT solver (`K20Tables.lean`, `K20Orig.lean`), and the conclusion comes from
`SystemCBGraph.eventuallyStable_chains`, with 10 link-disjoint chains to every edge router.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  FatTree.GuardedProof.reach_of FatTree.GuardedProof.K20.facts
    FatTree.GuardedProof.K20.chains_ok FatTree.GuardedProof.K20.noself F hF hk

end FatTree.Guarded.K20
