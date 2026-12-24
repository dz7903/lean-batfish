import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Main

/-!
# VF for the fat tree with 20 pods, policy `guarded`

The CB-graph of `FatTreeVF.graph`, instantiated on the network: the route lists `U` are
computed (`FatTreeVF.Utab`, six rounds of propagation), and the checks that make the CB-graph's
verification conditions hold, and the certificates of 10 link-disjoint chains to the route
predicate of each edge router, are checked by `native_decide`.
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

namespace VF

/-- The routes each router may hold for the destination. -/
def UT : Array (Array Route) := FatTreeVF.Utab network 6

def U (i : Nat) : Array Route := UT[i]!

theorem ho : 300 < network.size := by native_decide

/-- `edge0_0`, the origin of the destination. -/
def o : Fin network.size := ⟨300, ho⟩

theorem o_host : FatTree.hostOf network o = "edge0_0" := by native_decide

def R : List (Root network.size Bool) := FatTreeVF.roots network U o

def E : List (Edge network.size Bool) := FatTreeVF.edges network U o

def S : Search network.size Bool := Search.make R E

/-- The chains, found by search (the check does not trust the search). -/
def cert (f : Fin network.size × Bool) : List Chain := S.findChains 10 f.1 f.2

theorem hall : FatTreeVF.allB network U = true := by native_decide

theorem hcert : (FatTreeVF.targets network).all
    (fun f => chainsOk R E 9 f.1 f.2 (cert f)) = true := by native_decide

end VF

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) :=
  FatTreeVF.requirement_except network VF.U VF.o VF.hall 9 VF.cert VF.hcert F hF hk

end FatTree.Guarded.K20
