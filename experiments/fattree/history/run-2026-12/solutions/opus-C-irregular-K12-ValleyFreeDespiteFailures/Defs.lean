import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Roles, interfaces and the table of links of the 12-pod `irregular` fat tree
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The roles of the routers, for the destination `10.0.0.0/24` of `edge0_0`. -/
inductive Role where
  /-- `edge0_0`, the origin. -/
  | e0
  /-- The other edge routers of pod 0. -/
  | e0x
  /-- The edge routers of the other pods. -/
  | ep
  /-- The aggregation routers of pod 0. -/
  | a0
  /-- The aggregation routers of the other pods. -/
  | ap
  /-- The cores. -/
  | c
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e0
  else if h.startsWith "edge0_" then .e0x
  else if h.startsWith "edge" then .ep
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .ap
  else .c

/-- The role of router `i`. -/
def role (i : Nat) : Role := roleOfHost (configAt snapshot i).hostname

/-- `65000:1`: a route that went down a link. -/
def down : Community := .standard 4259840001

/-- The AS paths of routes at pod-0 aggregation routers. -/
def reA0 : Regex := re% "^4200000200$"
/-- The AS paths at cores: through a pod-0 aggregation router (possibly drained). -/
def reC : Regex := re% "^(4200000101 4200000101 4200000101 |)420000010[0-5] 4200000200$"
/-- The AS paths at aggregation routers of other pods: through a core. -/
def reAp : Regex := re% "^42001000([0-2][0-9]|3[0-5]) (4200000101 4200000101 4200000101 |)420000010[0-5] 4200000200$"
/-- The AS paths at the other edge routers of pod 0: through a pod-0 aggregation router. -/
def reE0x : Regex := re% "^(4200000101 4200000101 4200000101 |)420000010[0-5] 4200000200$"
/-- The AS paths at edge routers of other pods. -/
def reEp : Regex := re% "^((42000(0[2-57-9]|10)10[0-5]|64[6-8]0[0-5]) (42000(0[2-57-9]|10)10[0-5]|64[6-8]0[0-5]) |(42000(0[2-57-9]|10)10[0-5]|64[6-8]0[0-5]) |)(42000(0[2-57-9]|10)10[0-5]|64[6-8]0[0-5]) 42001000([0-2][0-9]|3[0-5]) (4200000101 4200000101 4200000101 |)420000010[0-5] 4200000200$"

/-- The BGP attributes of a route at a router of role `ρ`. -/
def AttrOk : Role → BgpAttrs → Prop
  | .e0, a => a.asPath.render = "" ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | .a0, a => Regex.find reA0 a.asPath.render = true ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | .c, a => Regex.find reC a.asPath.render = true ∧ a.communities.contains down = false ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | .ap, a => Regex.find reAp a.asPath.render = true ∧ a.communities.contains down = true ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | .e0x, a => Regex.find reE0x a.asPath.render = true ∧ a.communities.contains down = true ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | .ep, a => Regex.find reEp a.asPath.render = true ∧ a.communities.contains down = true ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The interface of role `ρ`: the routes for the destination a router of that role may hold. -/
def BIface (ρ : Role) (r : Route) : Prop := r.generated = false ∧ ∃ a, r.bgp = some a ∧ AttrOk ρ a

/-- The routes for the destination a router of role `ρ` may hold: BGP routes, and at `edge0_0` its connected route. -/
def Iface : Role → Route → Prop
  | .e0, r => BIface .e0 r ∨ (r.bgp = none ∧ r.generated = false)
  | ρ, r => BIface ρ r

/-- What a link is asked. -/
inductive Label where
  /-- The transfer keeps routes in the receiver's interface. -/
  | keep (s d : Role)
  /-- The transfer delivers a route in the receiver's interface. -/
  | deliver (s d : Role)
  /-- The direct export of a main-RIB route that is not a BGP route keeps it in the receiver's
  interface. -/
  | main (s d : Role)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Label.Pre : Label → Route → Prop
  | .keep s _, r => BIface s r
  | .deliver s _, r => BIface s r
  | .main _ _, r => r.bgp = none ∧ r.generated = false

def Label.Post : Label → Ip → Option Route → Prop
  | .keep _ d, _, o => ∀ z, o = some z → BIface d z
  | .deliver _ d, ip, o => ∃ z, o = some z ∧ BIface d z ∧ z.nextHop = .ip ip
  | .main _ d, _, o => ∀ z, o = some z → BIface d z

def Label.Err : Label → String → Prop
  | .keep _ _, _ => True
  | .deliver _ _, _ => False
  | .main _ _, _ => True

end FatTree.Irregular.K12.VF

namespace FatTree.Irregular.K12.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links of the network, each asked to keep routes in the receiver's interface. -/
def keepLinks : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun v => v.bgpLinks.toList.map fun l =>
    { sender := l.sender, receiver := v.index, session := l.session,
      label := .keep (role l.sender) (role v.index) }

end FatTree.Irregular.K12.VF

namespace FatTree.Irregular.K12.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links from `edge0_0`, for the direct export of its main-RIB routes. -/
def mainLinks : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun v => (v.bgpLinks.toList.filter (role ·.sender == .e0)).map
    fun l => { sender := l.sender, receiver := v.index, session := l.session, main := true,
               label := .main (role l.sender) (role v.index) }

end FatTree.Irregular.K12.VF

namespace FatTree.Irregular.K12.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links over which the converges-before graph needs a route delivered: from the sender's
role to the receiver's. -/
def deliverKind : Role → Role → Bool
  | .e0, .a0 | .a0, .c | .c, .ap | .ap, .ep | .a0, .e0x => true
  | _, _ => false

/-- The links asked to deliver a route. -/
def deliverLinks : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun v =>
    (v.bgpLinks.toList.filter fun l => deliverKind (role l.sender) (role v.index)).map
    fun l => { sender := l.sender, receiver := v.index, session := l.session,
               label := .deliver (role l.sender) (role v.index) }

/-- The links of the network and what is asked of each. -/
def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := keepLinks ++ mainLinks ++ deliverLinks
  Pre := Label.Pre
  Post := Label.Post
  Err := Label.Err

end FatTree.Irregular.K12.VF
