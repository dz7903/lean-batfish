import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Interfaces of the fat trees under `guarded`, for the destination `10.0.0.0/24`

Every router is given a role by its hostname, and the routes it may hold for the destination
are a predicate on their attributes (`P`): the AS path through its rendering and regexes, the
community `65000:1` (`DOWN`) by membership, and whether it is a BGP route.
-/

namespace FatTree.GuardedProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == dst

/-- The community `65000:1`, which marks a route that went down a link. -/
def down : Community := .standard 4259840001

/-- The roles: 0 for `edge0_0`, 1 for the other edge routers, 2 for the aggregation routers of
pod 0, 3 for the other aggregation routers, 4 for the cores. -/
def roleOf (host : String) : Nat :=
  if host == "edge0_0" then 0
  else if host.startsWith "edge" then 1
  else if host.startsWith "aggr0_" then 2
  else if host.startsWith "aggr" then 3
  else 4

/-- The paths of the routes of the aggregation routers of pod 0. -/
def reA0 : Regex := re% "^4200000200$"
/-- The paths of the routes of the cores: one aggregation router of pod 0 (the drained one
prepends its AS three more times), then `edge0_0`. -/
def reC : Regex := re% "^(420000010[0-9] 4200000200|4200000101 4200000101 4200000101 4200000101 4200000200)$"
/-- The paths of the routes of the other aggregation routers: a core, then a core's path. -/
def reA : Regex := re% "^42001000[0-9][0-9] (420000010[0-9] 4200000200|4200000101 4200000101 4200000101 4200000101 4200000200)$"

/-- The communities that keep a route from being sent are absent. -/
def Clean (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The interface of each role. -/
def P0 (r : Route) : Prop :=
  r.generated = false ∧ r.asPath.render = "" ∧ r.communities.contains down = false ∧ Clean r
def P1 (r : Route) : Prop := r.isBgpRoute = true ∧ r.nonRouting = false
def P2 (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.communities.contains down = false ∧ Clean r ∧
    reA0.find r.asPath.render = true
def P3 (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.communities.contains down = true ∧ Clean r ∧
    reA.find r.asPath.render = true
def P4 (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.communities.contains down = false ∧ Clean r ∧
    reC.find r.asPath.render = true

def P (role : Nat) (r : Route) : Prop :=
  match role with
  | 0 => P0 r
  | 1 => P1 r
  | 2 => P2 r
  | 3 => P3 r
  | _ => P4 r

/-- What a router of a role may receive: nothing for `edge0_0`, which only originates the
destination. -/
def R (role : Nat) (r : Route) : Prop :=
  match role with
  | 0 => False
  | k => P k r

/-- Labels of links: `10 * role of the sender + role of the receiver`. -/
def Pre (label : Nat) (r : Route) : Prop := P (label / 10) r ∧ r.bgp.isSome = true

/-- The precondition of the main-RIB routes `edge0_0` exports: its connected route. -/
def MainPre (label : Nat) (r : Route) : Prop := P (label / 10) r ∧ r.bgp = none

/-- What a link keeps within the receiver's interface. -/
def KeepPost (label : Nat) (_ : Ip) (o : Option Route) : Prop := ∀ z, o = some z → R (label % 10) z
def KeepErr (_ : Nat) (_ : String) : Prop := True

/-- What a link delivers: a route, whose next hop is the sender's address. -/
def GivePost (_ : Nat) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = dst
def GiveErr (_ : Nat) (_ : String) : Prop := False

/-- The labels of the links of the CB-graph. -/
def giveLabel (label : Nat) : Bool := label == 2 || label == 24 || label == 43 || label == 31 || label == 21

end FatTree.GuardedProof

namespace FatTree.GuardedProof
open LeanBatfish
theorem dst_eq : dst = { addr := { bits := 167772160 }, len := ⟨24, by decide⟩ } := by decide
end FatTree.GuardedProof
