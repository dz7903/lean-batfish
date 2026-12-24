import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.runs.trial.Main

/-!
# R at 20 pods, policy `guarded`: every router eventually selects a route for the destination

`Trial.reach_of_checks` proves the property for any network that passes `Trial.allChecks`;
here the checks are computed on the fat tree (`native_decide`): the routes each router can hold
for the destination (`closure`), and the distances from `edge0_0` along good links, all at most
4 (`edge0_0`, its aggregation routers, the cores, the other aggregation routers and the edge
routers of pod 0, the other edge routers).
-/

namespace FatTree.Guarded.K20

open LeanBatfish LeanBatfish.Model Trial

/-- The routes each router can hold for the destination. -/
def table : Array (Array Route) := closure network

def U (i : Nat) : Array Route := table.getD i #[]

/-- The index of `edge0_0`. -/
def origin : Nat := (network.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

def distTable : Array Nat := distances network U origin

def dist (i : Nat) : Nat := distTable.getD i 1000

theorem checks : allChecks network U dist origin 4 = true := by native_decide

theorem reach :
    network.system.EventuallyStable (Quiet network) network.init
      (Reach.Requirement network) :=
  reach_of_checks checks

end FatTree.Guarded.K20
