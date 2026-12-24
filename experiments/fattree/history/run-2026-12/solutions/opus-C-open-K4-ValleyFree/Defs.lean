import LeanBatfishLib
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree

/-!
# Interfaces and verification conditions of the links (4 pods, policy `open`)

Routers by index: `aggr<p>_<i>` is `2p + i`, `core<c>` is `8 + c`, `edge<p>_<x>` is `12 + 2p + x`.

The block is the destination `10.0.0.0/24`. A router's interface (`iface`) says which routes
for it the router may hold: BGP routes whose AS path renders as one of a few strings, with the
community `65000:1` (DOWN) present or absent, without `no-advertise` and `no-export`, not
generated, with MED 0, and either originated by the router itself (`edge0_0`) or learned over
eBGP (protocol `bgp`, distance 20, routing). `edge0_0` also holds its connected route
(`P 12`).

`table` lists the verification conditions of the links, proved by the solver in `Links.lean`:
* kind 0, every link: what the transfer gives of a route of the sender's interface is in the
  receiver's (`keep`);
* kind 2, the links out of `edge0_0`: the same for its main-RIB routes without BGP attributes,
  exported directly (`transferMain`);
* kind 1, the links of the CB-graph: the transfer delivers a route of the receiver's interface,
  with the sender's address as next hop.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- `s` is one of `l`. -/
def InS (s : String) : List String → Prop
  | [] => False
  | x :: xs => s = x ∨ InS s xs

/-- An interface: the renderings of the AS paths, whether DOWN (`65000:1`) is present, and
whether the route is originated by the router. -/
abbrev Iface := List String × Bool × Bool

/-- The BGP routes of interface `i`. -/
def Bmk (i : Iface) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ InS a.asPath.render i.1 ∧
    a.communities.contains (Community.standard 4259840001) = i.2.1 ∧
    a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false ∧
    r.generated = false ∧ r.metric = 0 ∧
    (if i.2.2 then a.receivedFrom = ReceivedFrom.self
     else r.protocol = RoutingProtocol.bgp ∧ r.admin = 20 ∧ r.nonRouting = false)

/-- The interface of each router. -/
def iface : Nat → Iface
  | 12 => ([""], false, true)
  | 0 => (["4200000200"], false, false)
  | 1 => (["4200000200"], false, false)
  | 8 => (["4200000100 4200000200"], false, false)
  | 9 => (["4200000100 4200000200"], false, false)
  | 10 => (["4200000101 4200000101 4200000101 4200000101 4200000200"], false, false)
  | 11 => (["4200000101 4200000101 4200000101 4200000101 4200000200"], false, false)
  | 2 => (["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"], true, false)
  | 4 => (["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"], true, false)
  | 6 => (["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"], true, false)
  | 3 => (["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"], true, false)
  | 5 => (["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"], true, false)
  | 7 => (["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"], true, false)
  | 13 => (["4200000100 4200000200",
      "4200000101 4200000101 4200000101 4200000101 4200000200"], true, false)
  | 14 => edgeIface "4200001100" "4200001101"
  | 15 => edgeIface "4200001100" "4200001101"
  | 16 => edgeIface "4200002100" "4200002101"
  | 17 => edgeIface "4200002100" "4200002101"
  | 18 => edgeIface "4200003100" "4200003101"
  | 19 => edgeIface "4200003100" "4200003101"
  | _ => ([], false, false)
where
  /-- An edge router of pod 1, 2 or 3, under aggregation routers of ASes `a0` and `a1`. -/
  edgeIface (a0 a1 : String) : Iface :=
    ([a0 ++ " 4200100000 4200000100 4200000200", a0 ++ " 4200100001 4200000100 4200000200",
      a1 ++ " 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      a1 ++ " 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"], true, false)

/-- Routes without BGP attributes, not generated, with metric 0: `edge0_0`'s connected route. -/
def Plain0 (r : Route) : Prop := r.bgp = none ∧ r.generated = false ∧ r.metric = 0

/-- The interface of router `v`. -/
def P (v : Nat) (r : Route) : Prop := Bmk (iface v) r ∨ (v = 12 ∧ Plain0 r)

/-! ## The verification conditions of the links -/

/-- A link's label: whether it delivers, whether it is about main-RIB routes, the sender's interface
and the receiver's. -/
abbrev Lbl := (Bool × Bool) × Iface × Iface

/-- The CB-edges: the routes to the destination go up from `edge0_0` to both aggregation routers
of pod 0, to the cores, down to the aggregation routers of the other pods, and to the edges. -/
def cbEdges : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 8), (0, 9), (1, 10), (1, 11), (8, 2), (8, 4), (8, 6), (10, 3), (10, 5),
   (10, 7), (0, 13), (2, 14), (2, 15), (4, 16), (4, 17), (6, 18), (6, 19)]

def keepLinks : List (LinkSpec Lbl) :=
  (List.range 20).flatMap fun v => (network.routers[v]!.bgpLinks.toList.map fun l =>
    { sender := l.sender, receiver := v, session := l.session, label := ((false, false), iface l.sender, iface v) })

def mainLinks : List (LinkSpec Lbl) :=
  (List.range 20).flatMap fun v => ((network.routers[v]!.bgpLinks.toList.filter (·.sender == 12)).map fun l =>
    { sender := l.sender, receiver := v, session := l.session, main := true,
      label := ((false, true), iface l.sender, iface v) })

def deliverLinks : List (LinkSpec Lbl) :=
  (List.range 20).flatMap fun v => ((network.routers[v]!.bgpLinks.toList.filter
    (fun l => cbEdges.contains (l.sender, v))).map fun l =>
    { sender := l.sender, receiver := v, session := l.session, label := ((true, false), iface l.sender, iface v) })

def table : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := keepLinks ++ mainLinks ++ deliverLinks
  Pre l r := if l.1.2 then Plain0 r else Bmk l.2.1 r
  Post l ip o := if l.1.1 then ∃ z, o = some z ∧ Bmk l.2.2 z ∧ z.nextHop = .ip ip
    else ∀ z, o = some z → Bmk l.2.2 z
  Err l _ := if l.1.1 then False else True

end FatTree.Open.K4.Sol
