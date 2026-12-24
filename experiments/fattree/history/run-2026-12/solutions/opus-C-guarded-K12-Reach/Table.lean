import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Interfaces and the link table of the fat tree with 12 pods, policy `guarded`

The routes each router may hold for the destination, by the router's role, and the table of
the BGP links with what is asked of each: that the transfer keeps routes within the receiver's
interface (`keep`), and, on the links the CB-graph uses, that it delivers one (`deliver`).
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The roles of the routers for the destination. -/
inductive Role
  | e00 | e | a0 | a | c
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Kind
  | keep | keepMain | deliver
  deriving DecidableEq, Repr, Lean.ToExpr

structure Label where
  kind : Kind
  src : Role
  dst : Role
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge" then .e
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .a
  else .c

def roleOf (i : Nat) : Role := roleOfHost (configAt snapshot i).hostname

/-- The community `65000:1`: the route went down a link. -/
def down : Community := .standard 4259840001

/-- The communities that stop a route: none of them. -/
def Clean (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The AS paths of the routes a core holds: from a pod-0 aggregation router (drained or not),
from `edge0_0`. -/
def reCore : Regex := re% "^(420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The AS paths of the routes an aggregation router outside pod 0 holds: from a core. -/
def reAggr : Regex :=
  re% "^42001000[0-3][0-9] (420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The interfaces. -/
def iface : Role → Route → Prop
  | .e00, r => r.asPath.render = "" ∧ r.communities.contains down = false ∧ Clean r ∧
      r.generated = false ∧ ∀ a, r.bgp = some a → a.receivedFrom = .self
  | .e, r => r.nonRouting = false ∧ r.isBgpRoute = true
  | .a0, r => r.asPath.render = "4200000200" ∧ r.communities.contains down = false ∧ Clean r ∧
      r.nonRouting = false ∧ r.isBgpRoute = true
  | .a, r => reAggr.find r.asPath.render = true ∧ r.communities.contains down = true ∧ Clean r ∧
      r.nonRouting = false ∧ r.isBgpRoute = true
  | .c, r => reCore.find r.asPath.render = true ∧ r.communities.contains down = false ∧ Clean r ∧
      r.nonRouting = false ∧ r.isBgpRoute = true

def Pre (l : Label) (r : Route) : Prop :=
  match l.kind with
  | .keep => iface l.src r ∧ r.isBgpRoute = true
  | .keepMain => iface l.src r ∧ r.isBgpRoute = false
  | .deliver => iface l.src r ∧ r.isBgpRoute = true

def Post (l : Label) (ip : Ip) (o : Option Route) : Prop :=
  match l.kind with
  | .keep | .keepMain => ∀ z, o = some z → iface l.dst z ∧ z.isBgpRoute = true
  | .deliver => ∃ z, o = some z ∧ z.nextHop = .ip ip

def Err (l : Label) (_ : String) : Prop :=
  match l.kind with
  | .keep | .keepMain => True
  | .deliver => False

/-- The CB-graph's links: from `edge0_0` up to pod 0, up to the cores, down to the other pods,
and down to the edge routers. -/
def delivers : Role → Role → Bool
  | .e00, .a0 | .a0, .c | .c, .a | .a, .e | .a0, .e => true
  | _, _ => false

def linkSpecs : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let s := roleOf l.sender
    let d := roleOf r.index
    let base : LinkSpec Label :=
      { sender := l.sender, receiver := r.index, session := l.session,
        label := ⟨.keep, s, d⟩ }
    [base] ++ (if s == .e00 then [{ base with main := true, label := ⟨.keepMain, s, d⟩ }] else []) ++
      (if delivers s d then [{ base with label := ⟨.deliver, s, d⟩ }] else [])

def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := linkSpecs
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Guarded.K12.Proof
