import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Theory
import experiments.fattree.runs.trial.Routes

/-!
# R. Every router reaches the destination (20 pods, policy `irregular`)

By the CB-graph of `FatTree.ReachCB` (`Theory.lean`): the network passes its checks, with
the routes of `Routes.lean`, and every router's `.route` predicate ends a chain of the graph.
-/

namespace FatTree.Irregular.K20

open LeanBatfish LeanBatfish.Model FatTree.ReachCB

/-- What each router may hold for the destination. -/
def routesTab : Array (Array Route) := computeRoutes network

def routes (k : Nat) : Array Route := routesTab[k]?.getD #[]

theorem origin_lt : 300 < network.size := by native_decide

/-- `edge0_0`, the origin of the destination. -/
def origin : Fin network.size := ⟨300, origin_lt⟩

set_option maxRecDepth 100000 in
theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of network routes origin (by native_decide)

end FatTree.Irregular.K20
