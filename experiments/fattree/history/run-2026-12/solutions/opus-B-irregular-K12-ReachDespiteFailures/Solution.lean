import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Defs

/-!
# RF for the fat tree with 12 pods, policy `irregular`, by a CB-graph

The CB-graph is `Proof.graph` (`Graph.lean`), instantiated on the network with the computed
data of `Defs.lean`; the checks it needs and the chain certificates are settled by
computation. Eventual stability under failures comes from
`SystemCBGraph.eventuallyStable_chains` (in `Proof.reach_of_chains`): every edge router's `.dst`
predicate ends 6 pairwise link-disjoint chains, so any 5 failed links miss one of them.
-/

namespace FatTree.Irregular.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

namespace Proof

theorem checks_step : network.stepCheck = true := by native_decide

theorem checks_routers : (List.finRange network.size).all (routerCheck network U e00) = true := by
  native_decide

theorem checks_origin : e0Check network U e00 = true := by native_decide

theorem checks : Checks network U e00 := ⟨checks_step, checks_routers, checks_origin⟩

theorem chains_ok :
    (targetsOfN network).all (fun f => chainsOk (rootsOfN network e00F)
      (edgesOfN network (edgeCheckN network U e00)) 5 f.1 f.2 (certs f)) = true := by
  native_decide

end Proof

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  Proof.reach_of_chains network Proof.U Proof.e00 Proof.checks Proof.e00F rfl Proof.certs 5
    Proof.chains_ok F hF hk

end FatTree.Irregular.K12
