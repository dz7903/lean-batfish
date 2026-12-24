import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Generic
import experiments.fattree.runs.trial.Closure

/-!
# RF for the fat tree with 20 pods, policy `irregular`

The CB-graph of `Graph.lean` (`FatTree.RFProof.graph`) for this network, with the origin
`edge0_0` (router 300) and the routes for `dst` each router may hold computed by `closure`.
Its checks, and the 10 link-disjoint chains to `has` of every edge router (found by
`findChains`, checked by `chainsOk`), are evaluated by `native_decide`; the conclusion is
`SystemCBGraph.eventuallyStable_chains` with `k = 9` (`FatTree.RFProof.reach_of_checks`).
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model

namespace Proof

open LeanBatfish.Theory IndexedCBGraph FatTree.RFProof

def Uarr : Array (Array Route) := closure network

def UU (k : Nat) : Array Route := Uarr[k]!

theorem origin_lt : 300 < network.size := by native_decide

/-- `edge0_0`. -/
def origin : Fin network.size := ⟨300, origin_lt⟩

def search : Search network.size Idx := Search.make (roots network origin) (edges network UU origin)

def cert (f : Fin network.size × Idx) : List Chain := search.findChains 10 f.1 f.2

theorem checks : allOkB network UU origin 9 cert = true := by native_decide

end Proof

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  FatTree.RFProof.reach_of_checks network Proof.UU Proof.origin 9 Proof.cert Proof.checks F hF hk

end FatTree.Irregular.K20
