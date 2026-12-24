import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Proof

/-!
# VF for the fat tree with 40 pods, policy `guarded`

By a converges-before graph (`Trial.cbGraph`, a `SystemCBGraph` of the network) and
`SystemCBGraph.eventuallyStable_chains`: every edge router's predicate `has` ends 20 pairwise
link-disjoint chains of CB-edges, so it survives any 19 failed links. The verification
conditions of the CB-graph are proved in `Proof.lean` for any network that passes the checks
`allChecks`, which are evaluated here on the 40-pod network.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000 in
/-- The computed checks hold of the 40-pod network. -/
theorem Trial.checks : Trial.allChecks network Trial.certF = true := by native_decide

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Trial.stable Trial.checks F hF hk

end FatTree.Guarded.K40
