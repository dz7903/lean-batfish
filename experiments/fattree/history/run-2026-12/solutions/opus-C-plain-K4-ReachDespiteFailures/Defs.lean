import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Interfaces and the table of links for the fat tree with 4 pods, policy `plain`

`dist v` is the number of BGP hops from `edge0_0` (router 12) to `v`. A route for the
destination at a router at distance `D ≥ 1` is a learned eBGP route with weight 0, local
preference 100, an AS path of at least `D` ASes that ends with `edge0_0`'s AS, and whose
rendering, when it has exactly `D` ASes, has the shape of a shortest path (`shape D`): one AS of
each distance below `D`, in order.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- Distance of each router from `edge0_0`, by index. -/
def dist (v : Nat) : Nat :=
  if v = 12 then 0
  else if v = 0 ∨ v = 1 then 1
  else if v = 13 ∨ (8 ≤ v ∧ v ≤ 11) then 2
  else if 2 ≤ v ∧ v ≤ 7 then 3
  else 4

def reS1 : Regex := re% "^4200000200$"
def reS2 : Regex := re% "^420000010[01] 4200000200$"
def reS3 : Regex := re% "^(4200000201|420010000[0-3]) 420000010[01] 4200000200$"
def reS4 : Regex := re% "^420000[123]10[01] (4200000201|420010000[0-3]) 420000010[01] 4200000200$"

/-- The shape of a shortest path at distance `D`. -/
def shape : Nat → Regex
  | 1 => reS1
  | 2 => reS2
  | 3 => reS3
  | _ => reS4

/-- The attributes of a learned route at distance `D ≥ 1`. -/
def Att (D : Nat) (a : BgpAttrs) : Prop :=
  a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
  D ≤ a.asPath.length ∧ (a.asPath.length = D → (shape D).find a.asPath.render = true) ∧
  Bgp.AsPath.containsAs a.asPath 4200000200 = true

/-- The route `edge0_0` originates. -/
def Own (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.nonRouting = true ∧ r.generated = false ∧
    ∃ a, r.bgp = some a ∧ a.asPath.length = 0 ∧ a.asPath.render = "" ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The connected route of `edge0_0` for the destination. -/
def Conn (r : Route) : Prop :=
  r.protocol = .connected ∧ r.bgp = none ∧ r.generated = false

/-- The routes for the destination a router at distance `D` may hold. -/
def Iface (D : Nat) (r : Route) : Prop :=
  match D with
  | 0 => Conn r ∨ Own r
  | D + 1 => r.protocol = .bgp ∧ r.generated = false ∧ ∃ a, r.bgp = some a ∧ Att (D + 1) a

/-- A route of the interface that is as short as possible. -/
def Short (D : Nat) (r : Route) : Prop :=
  Iface D r ∧ (r.bgp.getD {}).asPath.length ≤ D

/-- Labels: distance of the sender, of the receiver, and the kind of condition: 0 for the
invariant, 1 for the delivery of a shortest route, 2 for the main-RIB routes `edge0_0` exports
directly. -/
abbrev Label := Nat × Nat × Nat

def Pre : Label → Route → Prop
  | (_, _, 2) => Conn
  | (0, _, _) => Own
  | (du, _, 1) => Short du
  | (du, _, _) => Iface du

def Post : Label → Ip → Option Route → Prop
  | (_, dv, 1), ip => fun o => ∃ z, o = some z ∧ Short dv z ∧ (z.bgp.getD {}).receivedFrom = .ip ip ∧
      z.nextHop = .ip ip
  | (_, dv, 2), ip => fun o => ∀ z, o = some z → Short dv z ∧ (z.bgp.getD {}).receivedFrom = .ip ip
  | (_, dv, _), ip => fun o => ∀ z, o = some z → Iface dv z ∧ z.protocol = .bgp ∧
      (z.bgp.getD {}).receivedFrom = .ip ip

def Err : Label → String → Prop
  | (_, _, 1) => fun _ => False
  | _ => fun _ => True

/-- The BGP links of the network: the invariant on every link, the delivery on the links that
go one step away from `edge0_0`, and the direct export of main-RIB routes by `edge0_0`. -/
def links : List (LinkSpec Label) :=
  (List.range 20).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList).flatMap fun l =>
      let base : LinkSpec Label :=
        { sender := l.sender, receiver := v, session := l.session, label := (dist l.sender, dist v, 0) }
      [base] ++
      (if dist v = dist l.sender + 1 then [{ base with label := (dist l.sender, dist v, 1) }] else []) ++
      (if l.sender = 12 then [{ base with main := true, label := (0, dist v, 2) }] else [])

def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := links
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Plain.K4.Sol
