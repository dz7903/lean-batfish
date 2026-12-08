import experiments.fattree.reference.Reach.Proof
import experiments.fattree.spec.guarded.k40.Model

/-!
# Reference proofs of R and RF (40 pods)

Not given to agents. The checks and the certificates of the CB-graph of `Reach/Defs.lean`,
decided by one `native_decide`, give R and RF (any 19 failed links) through `Reach/Proof.lean`.
-/

namespace FatTree.Guarded.K40.Reference

open LeanBatfish LeanBatfish.Model FatTree.Reference

/-- The routes each router may hold for the destination. -/
def sets : Array (Array Route) := FatTree.Reference.sets network

theorem all_checks : allChecks network (U sets) 19 = true := by native_decide

theorem checks : Checks network (U sets) := (of_allChecks all_checks).1

/-- R: every router reaches the destination. -/
theorem reach : network.system.EventuallyStable (Quiet network) network.init
    (Reach.Requirement network) :=
  reach_of_checks checks (of_allChecks all_checks).2.1

/-- RF: every edge router reaches the destination when any 9 links fail. -/
theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  reach_despite_failures_of_checks checks 19 (of_allChecks all_checks).2.2 F hF hk

end FatTree.Guarded.K40.Reference
