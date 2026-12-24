import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Generic
import experiments.fattree.runs.trial.Universe

/-!
# RF for the fat tree with 40 pods, policy `guarded`

The CB-graph `FatTree.Trial.graph` (`Generic.lean`), for the routes `Uarr` each router may hold
for the destination (`Universe.lean`), concluded by `SystemCBGraph.eventuallyStable_chains`:
each edge router ends 20 link-disjoint chains of CB-edges from `edge0_0`, so 19 failed links
leave one of them. All the facts about the network are one Boolean check (`allChecksB`),
evaluated once.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model FatTree.Trial

/-- The routes each router may hold for the destination. -/
def Uarr : Array (Array Route) := routeUniverse network 12

def Uf (i : Nat) : Array Route := Uarr.getD i #[]

theorem e0_lt : 1200 < network.size := by native_decide

/-- `edge0_0`, which originates the destination. -/
def e0 : Fin network.size := ⟨1200, e0_lt⟩

theorem allChecks_ok : allChecksB network Uf e0 19 = true := by native_decide

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) :=
  reach_of_allChecks network Uf e0 19 allChecks_ok F hF hk

end FatTree.Guarded.K40
