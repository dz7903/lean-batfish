import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Interfaces of the routers for the destination, and the table of the BGP links

The routers of the fat tree with 4 pods under `guarded`, by role:

* `e00`: `edge0_0` (router 12), which originates the destination;
* `a0`: the aggregation routers of pod 0 (routers 0 and 1);
* `core`: the cores (routers 8 to 11);
* `ap`: the aggregation routers of the other pods (routers 2 to 7);
* `edge`: the other edge routers (routers 13 to 19).

The interface of a role (`I`) is a predicate on the attributes of a route for the destination:
its AS path (through its rendering and regexes), its communities, and a few flags.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

inductive Role
  | e00 | a0 | coreL | coreR | apL | apR | edge
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of router `i`. -/
def roleOf (i : Nat) : Role :=
  if i = 12 then .e00
  else if i < 2 then .a0
  else if i < 8 then (if i % 2 = 0 then .apL else .apR)
  else if i < 10 then .coreL
  else if i < 12 then .coreR
  else .edge

/-- The community `65000:1` (`DOWN`): the route went down a link. -/
def down : Community := .standard 4259840001

/-- What may be sent on: no `no-advertise` nor `no-export`. -/
def Sendable (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The BGP routes of `edge0_0` for the destination: its own. -/
def JE00 (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ a.receivedFrom = .self ∧ a.asPath.render = "" ∧
    a.communities.contains down = false ∧ Sendable a

/-- The attributes of the BGP routes for the destination that a router of the role may hold:
`aggr0_0` and `aggr0_1` hold the route of `edge0_0`; the cores linked to `aggr0_0` (`coreL`)
and to the drained `aggr0_1` (`coreR`) hold the route through it; the other aggregation routers
hold a route through one of their cores, which went down. -/
def Attrs : Role → BgpAttrs → Prop
  | .e00, _ => True
  | .a0, a => a.asPath.render = "4200000200" ∧ a.communities.contains down = false ∧ Sendable a
  | .coreL, a => a.asPath.render = "4200000100 4200000200" ∧ Sendable a
  | .coreR, a =>
    a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧ Sendable a
  | .apL, a =>
    (a.asPath.render = "4200100000 4200000100 4200000200" ∨
      a.asPath.render = "4200100001 4200000100 4200000200") ∧
    a.communities.contains down = true ∧ Sendable a
  | .apR, a =>
    (a.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      a.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
    a.communities.contains down = true ∧ Sendable a
  | .edge, _ => True

/-- The BGP routes for the destination a router of the role may hold. -/
def J : Role → Route → Prop
  | .e00, r => JE00 r
  | ρ, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ r.nonRouting = false ∧ Attrs ρ a

/-- The interface of a role: the routes for the destination its tables may hold. `edge0_0`
also holds its connected route, which has no BGP attributes. -/
def I : Role → Route → Prop
  | .e00, r => r.generated = false ∧ ∀ a, r.bgp = some a →
      a.receivedFrom = .self ∧ a.asPath.render = "" ∧ a.communities.contains down = false ∧
        Sendable a
  | ρ, r => J ρ r

/-- The links over which a route for the destination must go through. -/
def delivers : Role → Role → Bool
  | .e00, .a0 | .a0, .coreL | .a0, .coreR | .a0, .edge | .coreL, .apL | .coreR, .apR
  | .apL, .edge | .apR, .edge => true
  | _, _ => false

inductive Lbl
  /-- The transfer keeps the BGP routes within the receiver's interface. -/
  | keep (u v : Role)
  /-- The transfer of what the sender exports from its main RIB keeps routes within the
  receiver's interface. -/
  | keepMain (u v : Role)
  /-- The transfer delivers a route of the receiver's interface. -/
  | deliver (u v : Role)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Lbl.Pre : Lbl → Route → Prop
  | .keep u _, r => J u r
  | .keepMain u _, r => I u r
  | .deliver u _, r => J u r

def Lbl.Post : Lbl → Ip → Option Route → Prop
  | .keep _ v, _, o => ∀ z, o = some z → J v z
  | .keepMain _ v, _, o => ∀ z, o = some z → J v z
  | .deliver _ v, ip, o => ∃ z, o = some z ∧ J v z ∧ z.nextHop = .ip ip

def Lbl.Err : Lbl → String → Prop
  | .keep _ _, _ => True
  | .keepMain _ _, _ => True
  | .deliver _ _, _ => False

/-- The links of a router: from each BGP neighbor. -/
def linksOf (v : Nat) : List (LinkSpec Lbl) :=
  (network.routers[v]!.bgpLinks.toList.map fun l =>
    { sender := l.sender, receiver := v, session := l.session,
      label := .keep (roleOf l.sender) (roleOf v) }) ++
  (network.routers[v]!.bgpLinks.toList.filterMap fun l =>
    if roleOf l.sender = .e00 then
      some { sender := l.sender, receiver := v, session := l.session, main := true,
             label := .keepMain (roleOf l.sender) (roleOf v) }
    else none) ++
  (network.routers[v]!.bgpLinks.toList.filterMap fun l =>
    if delivers (roleOf l.sender) (roleOf v) then
      some { sender := l.sender, receiver := v, session := l.session,
             label := .deliver (roleOf l.sender) (roleOf v) }
    else none)

def dstP : Prefix := .make (.ofOctets 10 0 0 0) ⟨24, by decide⟩

/-- The table of the links. -/
def table : LinkTable Lbl where
  net := some dstP
  cfg u := network.routers[u]!.config
  links := (List.range 20).flatMap linksOf
  Pre := Lbl.Pre
  Post := Lbl.Post
  Err := Lbl.Err

end FatTree.Guarded.K4.Proof
