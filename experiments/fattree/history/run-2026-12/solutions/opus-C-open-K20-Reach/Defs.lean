import LeanBatfishLib
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOrigin

/-!
# Interfaces of the proof of `FatTree.Open.K20.reach`

The routes each router may hold for the destination, as predicates on a route's attributes.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Lean

/-- The community `65000:1` (DOWN): the route went down a link. -/
def down : Community := .standard 4259840001

/-- The AS path ends with `edge0_0`'s AS (the regex of `FromOrigin`). -/
def reOrig : Regex := re% "(^| )4200000200$"
/-- A path a core holds: an aggregation router of pod 0 (prepended four times by the drained
`aggr0_1`), then `edge0_0`. -/
def reCore : Regex :=
  re% "^(42000001[0-9][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- A path an aggregation router outside pod 0 holds: a core, then a core's path. -/
def reAggrP : Regex :=
  re% "^42001000[0-9][0-9] (42000001[0-9][0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The kinds of routers. -/
inductive K where
  | e00 | edge | aggr0 | aggrP | core
  deriving DecidableEq, Inhabited, Repr, ToExpr

/-- The kind of a router, by its hostname. -/
def kindOf (h : String) : K :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge" then .edge
  else if h.startsWith "aggr0_" then .aggr0
  else if h.startsWith "aggr" then .aggrP
  else .core

/-- A BGP route learned from a neighbor whose attributes satisfy `Q`. -/
def Learned (Q : BgpAttrs → Prop) (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Q a

/-- No community keeps the route from being exported. -/
def Exportable (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- What `edge0_0` holds in its BGP RIB for the destination: its own route. -/
def OwnE00 (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧
    a.communities.contains down = false ∧ Exportable a ∧ a.receivedFrom = .self

/-- The routes a router of kind `k` takes into its BGP RIB for the destination. -/
def Pin : K → Route → Prop
  | .e00 => OwnE00
  | .aggr0 => Learned fun a => a.asPath.render = "4200000200" ∧ a.communities.contains down = false ∧
      Exportable a
  | .core => Learned fun a => reCore.find a.asPath.render = true ∧
      reOrig.find a.asPath.render = true ∧ Exportable a
  | .aggrP => Learned fun a => reAggrP.find a.asPath.render = true ∧
      reOrig.find a.asPath.render = true ∧ a.communities.contains down = true ∧ Exportable a
  | .edge => Learned fun a => reOrig.find a.asPath.render = true

/-- The routes a router of kind `k` holds for the destination in any table: for `edge0_0`
also its connected route. -/
def Pk : K → Route → Prop
  | .e00 => fun r => (r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false) ∨ OwnE00 r
  | k => Pin k

/-- What a link must do. -/
inductive Mode where
  /-- Deliver a route to the receiver. -/
  | deliver
  /-- Keep what it delivers within the receiver's interface. -/
  | keep
  /-- The same, for a main-RIB route that is not a BGP route (`edge0_0`'s connected route). -/
  | keepMain
  deriving DecidableEq, Inhabited, Repr, ToExpr

structure Lbl where
  src : K
  dst : K
  mode : Mode
  deriving DecidableEq, Inhabited, Repr, ToExpr

/-- The precondition of a link. -/
def Pre (l : Lbl) (r : Route) : Prop :=
  match l.mode with
  | .keepMain => r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false
  | _ => Pin l.src r

/-- The postcondition of a link. -/
def Post (l : Lbl) (ip : Ip) (o : Option Route) : Prop :=
  match l.mode with
  | .deliver => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ Pin l.dst z
  | _ => ∀ z, o = some z → Pin l.dst z

def Err (l : Lbl) (_ : String) : Prop :=
  match l.mode with
  | .deliver => False
  | _ => True

end FatTree.Open.K20.Sol
