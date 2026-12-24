import LeanBatfishLib
import experiments.fattree.spec.Properties.Reach

/-!
# Interfaces and link table for the fat trees under policy `guarded`

Generic in the network: the routers are classified by hostname (`Kind`), and the routes each
kind of router may hold for the destination are given by a predicate on their attributes
(`IfaceA`): the rendering of the AS path (a regular expression) and the community `65000:1`
(`DOWN`).
-/

namespace FatTree.GuardedProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The kinds of routers, for the destination `edge0_0`'s server subnet. -/
inductive Kind where
  | e00 | e0 | ep | a0 | ap | core | other
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def kindOfHost (h : String) : Kind :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "edge" then .ep
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .ap
  else if h.startsWith "core" then .core
  else .other

def kindOf (N : Network) (i : Nat) : Kind :=
  match N.routers[i]? with
  | some r => kindOfHost r.config.hostname
  | none => .other

/-- The community `65000:1` that marks a route that went down a link. -/
def down : Community := .standard 4259840001

def reA0 : Regex := re% "^4200000200$"
def reCore : Regex := re% "^(42000001[0-9][0-9] )+4200000200$"
def reAp : Regex := re% "^4200100[0-9]+ (42000001[0-9][0-9] )+4200000200$"
def reEp : Regex := re% "^42000[0-9]+ 4200100[0-9]+ (42000001[0-9][0-9] )+4200000200$"

/-- The route carries neither `no-advertise` nor `no-export`. -/
def Clean (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The BGP attributes of the routes for the destination a router of kind `k` may hold. -/
def IfaceA : Kind → BgpAttrs → Prop
  | .e00, a => a.asPath.render = "" ∧ a.communities.contains down = false ∧ Clean a
  | .a0, a => a.asPath.render = "4200000200" ∧ a.communities.contains down = false ∧ Clean a
  | .core, a => reCore.find a.asPath.render = true ∧ a.communities.contains down = false ∧ Clean a
  | .ap, a => reAp.find a.asPath.render = true ∧ a.communities.contains down = true ∧ Clean a
  | .e0, a => reCore.find a.asPath.render = true ∧ a.communities.contains down = true ∧ Clean a
  | .ep, a => reEp.find a.asPath.render = true ∧ a.communities.contains down = true ∧ Clean a
  | .other, _ => False

/-- A BGP route for the destination that a router of kind `k` may hold. -/
def Iface (k : Kind) (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ IfaceA k a

/-- The links along which the CB-graph passes a selected route. -/
def deliv : Kind × Kind → Bool
  | (.e00, .a0) | (.a0, .core) | (.a0, .e0) | (.core, .ap) | (.ap, .ep) => true
  | _ => false

/-- A label: the kinds of the sender and the receiver, and whether the condition is about a
main-RIB route of `edge0_0` exported directly (a route without BGP attributes). -/
abbrev Label := Kind × Kind × Bool

def LPre (l : Label) (r : Route) : Prop :=
  if l.2.2 then r.bgp = none ∧ r.generated = false else Iface l.1 r

def LPost (l : Label) (ip : Ip) (o : Option Route) : Prop :=
  if l.2.2 = false ∧ deliv (l.1, l.2.1) then ∃ z, o = some z ∧ Iface l.2.1 z ∧ z.nextHop = .ip ip
  else ∀ z, o = some z → Iface l.2.1 z

def LErr (l : Label) (_ : String) : Prop := l.2.2 = true ∨ deliv (l.1, l.2.1) = false

/-- The link of router `r` from `l.sender`, as a link of the table. -/
def specOf (N : Network) (r : Router) (l : BgpLink) (main : Bool) : LinkSpec Label :=
  { sender := l.sender, receiver := r.index, session := l.session, main
    label := (kindOf N l.sender, kindOf N r.index, main) }

/-- The BGP links of the network, as the table of their verification conditions; the links
from `edge0_0` once more for its main-RIB routes. -/
def linkTable (N : Network) : LinkTable Label where
  net := some FatTree.dst
  cfg i := (N.routers[i]?.map (·.config)).getD default
  links := N.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    specOf N r l false :: (if kindOf N l.sender = .e00 then [specOf N r l true] else [])
  Pre := LPre
  Post := LPost
  Err := LErr

end FatTree.GuardedProof
