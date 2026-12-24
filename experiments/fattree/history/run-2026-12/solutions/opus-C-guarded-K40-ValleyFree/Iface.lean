import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Interfaces of the routers for the destination

The routes a router may hold for the destination `10.0.0.0/24` (`FatTree.dst`), by the role of
the router in the fat tree, as predicates on the route's attributes: protocol, marks, the
rendering of its AS path (regular expressions) and the community `65000:1` (`down`).
-/

namespace FatTree.Guarded.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The roles: `edge0_0`, the other edge routers of pod 0, the edge routers of other pods,
the aggregation routers of pod 0, those of other pods, the cores. -/
inductive Role | e00 | e0 | e | a0 | a | c | other
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOf (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "edge" then .e
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .a
  else if h.startsWith "core" then .c
  else .other

/-- The community a route gets when it goes down a link. -/
def down : Community := .standard 4259840001

/-- AS paths, as rendered. An aggregation router of pod 0 is `42000001xx`, any aggregation
router `42000pp1xx`, a core `4200100ccc`, `edge0_0` is `4200000200`. -/
def reA0 : Regex := re% "^4200000200$"
def reC : Regex :=
  re% "^(42000001[01][0-9] 42000001[01][0-9] 42000001[01][0-9] )?42000001[01][0-9] 4200000200$"
def reA : Regex :=
  re% "^4200100[0-3][0-9][0-9] (42000001[01][0-9] 42000001[01][0-9] 42000001[01][0-9] )?42000001[01][0-9] 4200000200$"
def reE : Regex :=
  re% "^(42000[0-3][0-9]1[01][0-9] 42000[0-3][0-9]1[01][0-9] 42000[0-3][0-9]1[01][0-9] )?42000[0-3][0-9]1[01][0-9] 4200100[0-3][0-9][0-9] (42000001[01][0-9] 42000001[01][0-9] 42000001[01][0-9] )?42000001[01][0-9] 4200000200$"

/-- The route carries neither `no-advertise` nor `no-export`. -/
def NoNx (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- `edge0_0`'s own BGP route for the destination. -/
def IfB (r : Route) : Prop := ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.nonRouting = true ∧
  a.asPath.render = "" ∧ a.communities.contains down = false ∧ a.receivedFrom = .self ∧ NoNx a

/-- A BGP route whose path is in `re`, with or without the community `down`. -/
def IfR (re : Regex) (dn : Bool) (r : Route) : Prop :=
  r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧
    re.find a.asPath.render = true ∧ a.communities.contains down = dn ∧ NoNx a

def IfRE (re : Regex) (r : Route) : Prop :=
  r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ re.find a.asPath.render = true ∧
    NoNx a

/-- The interface of each role. -/
def Iface : Role → Route → Prop
  | .e00, r => r.generated = false ∧ ((r.bgp = none ∧ r.protocol = .connected) ∨ IfB r)
  | .a0, r => r.generated = false ∧ IfR reA0 false r
  | .c, r => r.generated = false ∧ IfR reC false r
  | .a, r => r.generated = false ∧ IfR reA true r
  | .e0, r => r.generated = false ∧ IfRE reC r
  | .e, r => r.generated = false ∧ IfRE reE r
  | .other, _ => False

/-- What a link delivers to a router of each role: its interface, and for `edge0_0` only its
own BGP route. -/
def Recv : Role → Route → Prop
  | .e00, r => r.generated = false ∧ IfB r
  | x, r => Iface x r

end FatTree.Guarded.K40.Sol
