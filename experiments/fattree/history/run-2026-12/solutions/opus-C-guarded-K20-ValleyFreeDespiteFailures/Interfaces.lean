import LeanBatfishLib
import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Interfaces of the routers for the destination, by role

The routes each router may hold for `FatTree.dst`, as predicates on a route's attributes:
its AS path through its rendering and regexes, its communities by membership.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The roles of the routers for the destination. -/
inductive Role
  | e00 | e0 | a0 | core | aggr | edge
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOf (host : String) : Role :=
  if host == "edge0_0" then .e00
  else if host.startsWith "edge0_" then .e0
  else if host.startsWith "edge" then .edge
  else if host.startsWith "aggr0_" then .a0
  else if host.startsWith "aggr" then .aggr
  else .core

/-- The community `65000:1` (`DOWN`): the route went down a link. -/
def down : Community := .standard 4259840001

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- Paths at the aggregation routers of pod 0. -/
def reA0 : Regex := re% "^4200000200$"
/-- Paths at the cores and the edge routers of pod 0 other than `edge0_0`. -/
def reUp : Regex := re% "^(420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- Paths at the aggregation routers of the other pods. -/
def reAggr : Regex :=
  re% "^42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- Paths at the edge routers of the other pods. -/
def reEdge : Regex :=
  re% "^42000[01][0-9]10[0-9] 42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The communities that stop a route from being sent on are absent. -/
def Clean (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- `edge0_0`'s connected route to its servers. -/
def Connected (r : Route) : Prop :=
  r.protocol = .connected ∧ r.bgp = none ∧ r.generated = false ∧ r.nonRouting = false ∧ r.admin = 0

/-- `edge0_0`'s own BGP route. -/
def Originated (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧
    a.receivedFrom = .self ∧ a.communities.contains down = false ∧ Clean a

/-- A BGP route learned from a neighbor, with a path of `re`, and the community `DOWN` or not. -/
def Learned (re : Regex) (d : Bool) (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧
    ∃ a, r.bgp = some a ∧ Regex.find re a.asPath.render = true ∧
      a.communities.contains down = d ∧ Clean a

/-- The interface of a role. -/
def P : Role → Route → Prop
  | .e00, r => Connected r ∨ Originated r
  | .a0, r => Learned reA0 false r
  | .core, r => Learned reUp false r
  | .e0, r => Learned reUp true r
  | .aggr, r => Learned reAggr true r
  | .edge, r => Learned reEdge true r

end FatTree.Guarded.K20.Trial
