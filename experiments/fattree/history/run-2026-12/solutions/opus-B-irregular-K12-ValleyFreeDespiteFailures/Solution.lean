import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the fat tree with 12 pods, policy `irregular`

By the converges-before graph of `Graph.lean` (`Sol.graph`): its conditions are proved for any
network that passes the checks `Sol.checksB`, and its conclusion is drawn by
`SystemCBGraph.eventuallyStable_chains` from 6 link-disjoint chains for each edge router
(`Sol.cert`, checked by `chainsOk`). The checks and the chains are computed here.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

theorem sol_checks : Sol.checksB network Sol.U Sol.o Sol.c0 = true := by native_decide

theorem sol_chains : (Sol.targetsN network).all (fun f =>
    chainsOk (Sol.rootsN network Sol.o) (Sol.edgesN network Sol.U) 5 f.1 f.2 (Sol.cert f)) = true := by
  native_decide

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  Sol.main (Sol.checks_of sol_checks) Sol.cert (fun f hf => List.all_eq_true.mp sol_chains f hf)
    F hF hk

end FatTree.Irregular.K12
