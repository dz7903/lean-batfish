import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Interfaces and link table for `FatTree.Irregular.K20.reach`

The destination is `10.0.0.0/24`, originated by `edge0_0`. The routes each router may hold for
it are given by a predicate on its attributes, by the router's role (`Role`):

* `edge0_0`: its connected route, and the BGP route it originates (empty AS path, not tagged
  `65000:1`, non-routing);
* an aggregation router of pod 0: AS path `4200000200`, not tagged;
* a core: AS path `<aggr of pod 0> 4200000200`, not tagged;
* an aggregation router of another pod: AS path `<core> <aggr of pod 0> 4200000200`, tagged;
* any other edge router: any BGP route.

`table` lists every BGP link of the network with what is asked of it, for `link_classes`.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The community `65000:1`, which marks routes that went down a link. -/
def down : Community := .standard 4259840001

/-- The role of a router for the destination `10.0.0.0/24` of `edge0_0`. -/
inductive Role | e00 | a0 | core | aggr | edge
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOf (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .aggr
  else .edge

/-- What a link's condition asks: only that what it carries stays within the receiver's
interface (`keep`), that it also delivers a route (`deliver`), or the export of a main-RIB route
that is not a BGP route (`main`). -/
inductive Kind | keep | deliver | main
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

structure Lab where
  src : Role
  dst : Role
  kind : Kind
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- AS paths at the cores: an aggregation router of pod 0 (repeated if it is drained), then
`edge0_0`. -/
def reCore : Regex := match Regex.parse "^(420000010[0-9] )+4200000200$" with
  | .ok r => r | .error _ => .empty

/-- AS paths at the aggregation routers of the other pods: a core, an aggregation router of
pod 0, then `edge0_0`. -/
def reAggr : Regex := match Regex.parse "^42001000[0-9][0-9] (420000010[0-9] )+4200000200$" with
  | .ok r => r | .error _ => .empty

/-- The BGP routes `edge0_0` holds for the destination: its own, with an empty AS path, not
tagged, kept out of the main RIB. -/
def POrig (r : Route) : Prop :=
  (∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false) ∧
    r.generated = false ∧ r.nonRouting = true

/-- The interfaces: the routes each router may hold for the destination. -/
def P : Role → Route → Prop
  | .e00, r => (r.bgp = none ∧ r.generated = false ∧ r.protocol = .connected) ∨ POrig r
  | .a0, r => (∃ a, r.bgp = some a ∧ a.asPath.render = "4200000200" ∧
      a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false) ∧ r.generated = false
  | .core, r => (∃ a, r.bgp = some a ∧ reCore.find a.asPath.render = true ∧
      a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false) ∧ r.generated = false
  | .aggr, r => (∃ a, r.bgp = some a ∧ reAggr.find a.asPath.render = true ∧
      a.communities.contains down = true ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false) ∧ r.generated = false
  | .edge, r => (∃ a, r.bgp = some a) ∧ r.generated = false

/-- The precondition of a link's condition. -/
def Pre (l : Lab) (r : Route) : Prop :=
  match l.kind with
  | .main => r.bgp = none ∧ r.generated = false
  | _ => match l.src with
    | .e00 => POrig r
    | s => P s r

/-- The receiver's interface, made stronger at `edge0_0`: what it takes in is a BGP route. -/
def PIn : Role → Route → Prop
  | .e00 => POrig
  | d => P d

def Post (l : Lab) (ip : Ip) (o : Option Route) : Prop :=
  match l.kind with
  | .deliver => ∃ z, o = some z ∧ PIn l.dst z ∧ z.nextHop = .ip ip
  | _ => ∀ z, o = some z → PIn l.dst z

def Err (l : Lab) (_ : String) : Prop :=
  match l.kind with
  | .deliver => False
  | _ => True

def roleAt (i : Nat) : Role := roleOf (network.routers[i]!).config.hostname

/-- The links over which the CB-graph needs a route delivered. -/
def deliverPair : Role → Role → Bool
  | .e00, .a0 | .a0, .core | .core, .aggr | .aggr, .edge | .a0, .edge => true
  | _, _ => false

def labOf (u v : Nat) : Lab :=
  let s := roleAt u
  let d := roleAt v
  { src := s, dst := d, kind := if deliverPair s d then .deliver else .keep }

/-- Every BGP link of the network, seen from its receiver, and the export of `edge0_0`'s
main-RIB routes. -/
def links : List (LinkSpec Lab) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.flatMap fun l =>
      { sender := l.sender, receiver := v, session := l.session, label := labOf l.sender v } ::
      (if roleAt l.sender = .e00 then
        [{ sender := l.sender, receiver := v, session := l.session, main := true,
           label := { src := .e00, dst := roleAt v, kind := .main } }]
      else [])

def table : LinkTable Lab where
  net := some dst
  cfg := configAt snapshot
  links := links
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Irregular.K20.Sol
