import LeanBatfishLib
import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# Interfaces of the fat tree with 12 pods, policy `guarded`, for the destination 10.0.0.0/24

The routes a router may hold for the destination, by its role:

* `edge0_0` originates the destination: a route without AS path and without the community
  `65000:1` (DOWN);
* the aggregation routers of pod 0 learn it from `edge0_0` only: path `4200000200`, not DOWN;
* the cores learn it from the aggregation routers of pod 0 only: path `a 4200000200` or, from
  the drained `aggr0_1`, `a a a a 4200000200`, not DOWN;
* the aggregation routers of the other pods learn it from cores only, tagged DOWN;
* the other edge routers learn it only from above (any BGP route).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The role of a router for the destination. -/
inductive Role | e00 | aggr0 | edge | core | aggrP
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge" then .edge
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr0_" then .aggr0
  else .aggrP

/-- The role of router `i` (by the snapshot's configurations, in the order of the routers). -/
@[irreducible] def role (i : Nat) : Role := roleOfHost (configAt snapshot i).hostname

/-- The community DOWN, `65000:1`. -/
def downC : Community := .standard 4259840001

/-- The route went down a link. -/
def Down (r : Route) : Prop := r.communities.contains downC = true

/-- The route has none of the well-known communities that stop its export. -/
def Exportable (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The paths the aggregation routers of the other pods may hold: a core, then an aggregation
router of pod 0 (four times for the drained `aggr0_1`), then `edge0_0`. -/
def reAggrP : Regex :=
  re% "^42001000[0-3][0-9] (420000010[02345]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The interface of each role: what a router of that role may hold for the destination. -/
def Iface : Role → Route → Prop
  | .e00, r => ¬ Down r ∧ Exportable r ∧ r.asPath.render = "" ∧ r.generated = false ∧
      (r.bgp = none → r.protocol = .connected) ∧
      (r.bgp.isSome = true → r.nonRouting = true ∧ r.bgp.map (·.receivedFrom) = some .self)
  | .aggr0, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ ¬ Down r ∧ Exportable r ∧
      r.asPath.render = "4200000200"
  | .edge, r => r.isBgpRoute = true ∧ r.nonRouting = false
  | .core, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ ¬ Down r ∧ Exportable r ∧
      (r.asPath.render = "4200000100 4200000200" ∨
       r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∨
       r.asPath.render = "4200000102 4200000200" ∨
       r.asPath.render = "4200000103 4200000200" ∨
       r.asPath.render = "4200000104 4200000200" ∨
       r.asPath.render = "4200000105 4200000200")
  | .aggrP, r => r.isBgpRoute = true ∧ r.nonRouting = false ∧ Down r ∧ Exportable r ∧
      reAggrP.find r.asPath.render = true

/-- What a router may receive from a neighbor for the destination: `edge0_0` nothing. -/
def Recv : Role → Route → Prop
  | .e00, _ => False
  | r, z => Iface r z

/-- What is asked of a link: that it keeps routes within the receiver's interface, or also
that it delivers one. -/
inductive Kind | keep | deliver
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The label of a link: what is asked, and the roles of the sender and the receiver. -/
structure Lbl where
  kind : Kind
  src : Role
  dst : Role
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The links along which the destination travels. -/
def delivers : Role → Role → Bool
  | .e00, .aggr0 | .aggr0, .edge | .aggr0, .core | .core, .aggrP | .aggrP, .edge => true
  | _, _ => false

/-- The destination, 10.0.0.0/24. -/
abbrev dstP : Prefix := FatTree.dst

def Pre (l : Lbl) (r : Route) : Prop := Iface l.src r ∧ (l.kind = .deliver → r.bgp.isSome = true)

def Post (l : Lbl) (ip : Ip) : Option Route → Prop :=
  match l.kind with
  | .keep => fun o => ∀ z, o = some z → Recv l.dst z
  | .deliver => fun o => ∃ z, o = some z ∧ Iface l.dst z ∧ z.nextHop = .ip ip

def Err (l : Lbl) : String → Prop :=
  match l.kind with
  | .keep => fun _ => True
  | .deliver => fun _ => False

/-- The BGP links of the network, each with its label. -/
def linkSpecs : List (LinkSpec Lbl) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v, session := l.session
        label := { kind := if delivers (role l.sender) (role v) then .deliver else .keep
                   src := role l.sender, dst := role v } : LinkSpec Lbl }) ++
    (network.routers[v]!.bgpLinks.toList.filter (fun l => role l.sender == .e00)).map fun l =>
      { sender := l.sender, receiver := v, session := l.session, main := true
        label := { kind := .keep, src := role l.sender, dst := role v } : LinkSpec Lbl }

def table : LinkTable Lbl where
  net := some dstP
  cfg := configAt snapshot
  links := linkSpecs
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Guarded.K12.Trial
