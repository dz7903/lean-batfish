import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# Interfaces of the fat tree with 4 pods, policy `irregular`, for the destination

Router indices (checked in `Facts`): aggr0_0 = 0, aggr0_1 = 1, aggr1..3_x = 2..7,
core0..3 = 8..11, edge0_0 = 12, other edges = 13..19.

The interfaces say which routes for `dst` each router may hold, by the attributes of the
route: its AS path (through a regex on its rendering) and whether it carries the community
`DOWN` (65000:1).
-/

namespace FatTree.Irregular.K4.Sol

open Lean LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The roles of the routers for the destination. -/
inductive Role
  /-- `edge0_0`, the origin. -/
  | origin
  /-- The aggregation routers of pod 0. -/
  | aggr0
  /-- The cores linked to `aggr0_0` (core0, core1), and to `aggr0_1` (core2, core3). -/
  | coreL | coreR
  /-- The aggregation routers of the other pods linked to core0 and core1 (`aggr<p>_0`), and
  to core2 and core3 (`aggr<p>_1`). -/
  | aggrL | aggrR
  /-- The other edge routers. -/
  | edge
  deriving DecidableEq, Repr, Inhabited, ToExpr

def roleOf (i : Nat) : Role :=
  if i < 2 then .aggr0
  else if i < 8 then (if i % 2 = 0 then .aggrL else .aggrR)
  else if i < 10 then .coreL else if i < 12 then .coreR
  else if i = 12 then .origin else .edge

/-- The community 65000:1, which a route gets when it goes down a link. -/
def down : Community := .standard 4259840001

/-- The communities that would stop a route. -/
def Clean (x : Route) : Prop :=
  x.communities.contains Bgp.noAdvertise = false ∧ x.communities.contains Bgp.noExport = false

/-- A BGP route. -/
def IsBgp (x : Route) : Prop := x.bgp.isSome = true ∧ x.generated = false

/-- The path through `aggr0_0`, and through `aggr0_1` (which prepends its AS three times). -/
def pathL : String := "4200000100 4200000200"
def pathR : String := "4200000101 4200000101 4200000101 4200000101 4200000200"

/-- The routes for `dst` a router of role `ρ` may hold. -/
def Iface : Role → Route → Prop
  | .origin, x => x.generated = false ∧ (x.bgp = none ∨
      (IsBgp x ∧ x.asPath.render = "" ∧ x.communities.contains down = false ∧ Clean x))
  | .aggr0, x => IsBgp x ∧ x.asPath.render = "4200000200" ∧
      x.communities.contains down = false ∧ Clean x
  | .coreL, x => IsBgp x ∧ x.asPath.render = pathL ∧ x.communities.contains down = false ∧ Clean x
  | .coreR, x => IsBgp x ∧ x.asPath.render = pathR ∧ x.communities.contains down = false ∧ Clean x
  | .aggrL, x => IsBgp x ∧ (x.asPath.render = "4200100000 " ++ pathL ∨
      x.asPath.render = "4200100001 " ++ pathL) ∧ x.communities.contains down = true ∧ Clean x
  | .aggrR, x => IsBgp x ∧ (x.asPath.render = "4200100002 " ++ pathR ∨
      x.asPath.render = "4200100003 " ++ pathR) ∧ x.communities.contains down = true ∧ Clean x
  | .edge, x => IsBgp x

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Iface (roleOf i)

/-- What is asked of a link: the roles of its ends, and whether it must deliver a route. -/
structure Label where
  src : Role
  dst : Role
  deliver : Bool
  deriving DecidableEq, Repr, Inhabited, ToExpr

/-- The links that must deliver: those of the CB-edges. -/
def delivers (u v : Nat) : Bool :=
  match roleOf u, roleOf v with
  | .origin, .aggr0 => true
  | .aggr0, .coreL | .aggr0, .coreR => true
  | .aggr0, .edge => true
  | .coreL, .aggrL | .coreR, .aggrR => true
  | .aggrL, .edge | .aggrR, .edge => true
  | _, _ => false

/-- What a router of role `ρ` may receive: `edge0_0` receives nothing for `dst`. -/
def Recv : Role → Route → Prop
  | .origin, _ => False
  | ρ, x => Iface ρ x

def pre (l : Label) (r : Route) : Prop := Iface l.src r ∧ (l.deliver = true → IsBgp r)

def post (l : Label) (ip : Ip) (o : Option Route) : Prop :=
  if l.deliver then ∃ z, o = some z ∧ Recv l.dst z ∧ z.nextHop = .ip ip
  else ∀ z, o = some z → Recv l.dst z

def err (l : Label) (_ : String) : Prop := l.deliver = false

/-- The BGP links of the network, each from the sender to the receiver, with the session seen
from the receiver. The links from the origin also ask about its main-RIB routes. -/
def specs : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.map fun l =>
      ({ sender := l.sender, receiver := v, session := l.session, main := false
         label := ⟨roleOf l.sender, roleOf v, delivers l.sender v⟩ } : LinkSpec Label)) ++
    (network.routers[v]!.bgpLinks.toList.filterMap fun l =>
      if roleOf l.sender = .origin then
        some { sender := l.sender, receiver := v, session := l.session, main := true
               label := ⟨.origin, roleOf v, false⟩ }
      else none)

def table : LinkTable Label where
  net := some dst
  cfg u := network.routers[u]!.config
  links := specs
  Pre := pre
  Post := post
  Err := err

end FatTree.Irregular.K4.Sol
