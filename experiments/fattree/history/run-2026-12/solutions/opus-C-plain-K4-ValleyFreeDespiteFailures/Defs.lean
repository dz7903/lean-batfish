import LeanBatfishLib
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures

/-!
# Interfaces of the fat tree with 4 pods, policy `plain`

Routers by index: `aggr<p>_<i>` is `2p+i`, `core<c>` is `8+c`, `edge<p>_<x>` is `12+2p+x`.
`dist v` is the length of a shortest path from `edge0_0` (12) to `v`, and `shortPaths v` the
renderings of the AS paths of those shortest paths, as `v` hears them (most recent AS first).

The interface of a router (`P`) for the destination: a BGP route learned from a neighbor
(weight 0, local preference 100), whose AS path has `edge0_0`'s AS, is at least `dist v` long,
and if exactly that long renders as one of `shortPaths v`. At `edge0_0` itself, only routes
with an empty AS path, originated locally.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def dist : Nat → Nat
  | 0 => 1 | 1 => 1
  | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3
  | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2
  | 12 => 0 | 13 => 2
  | _ => 4

/-- The renderings of the shortest AS paths at each router. -/
def Short : Nat → String → Prop
  | 0, s => s = "4200000200"
  | 1, s => s = "4200000200"
  | 2, s => s = "4200100000 4200000100 4200000200" ∨ s = "4200100001 4200000100 4200000200"
  | 3, s => s = "4200100002 4200000101 4200000200" ∨ s = "4200100003 4200000101 4200000200"
  | 4, s => s = "4200100000 4200000100 4200000200" ∨ s = "4200100001 4200000100 4200000200"
  | 5, s => s = "4200100002 4200000101 4200000200" ∨ s = "4200100003 4200000101 4200000200"
  | 6, s => s = "4200100000 4200000100 4200000200" ∨ s = "4200100001 4200000100 4200000200"
  | 7, s => s = "4200100002 4200000101 4200000200" ∨ s = "4200100003 4200000101 4200000200"
  | 8, s => s = "4200000100 4200000200"
  | 9, s => s = "4200000100 4200000200"
  | 10, s => s = "4200000101 4200000200"
  | 11, s => s = "4200000101 4200000200"
  | 12, s => s = ""
  | 13, s => s = "4200000100 4200000200" ∨ s = "4200000101 4200000200"
  | 14, s => s = "4200001100 4200100000 4200000100 4200000200" ∨
      s = "4200001100 4200100001 4200000100 4200000200" ∨
      s = "4200001101 4200100002 4200000101 4200000200" ∨
      s = "4200001101 4200100003 4200000101 4200000200"
  | 15, s => s = "4200001100 4200100000 4200000100 4200000200" ∨
      s = "4200001100 4200100001 4200000100 4200000200" ∨
      s = "4200001101 4200100002 4200000101 4200000200" ∨
      s = "4200001101 4200100003 4200000101 4200000200"
  | 16, s => s = "4200002100 4200100000 4200000100 4200000200" ∨
      s = "4200002100 4200100001 4200000100 4200000200" ∨
      s = "4200002101 4200100002 4200000101 4200000200" ∨
      s = "4200002101 4200100003 4200000101 4200000200"
  | 17, s => s = "4200002100 4200100000 4200000100 4200000200" ∨
      s = "4200002100 4200100001 4200000100 4200000200" ∨
      s = "4200002101 4200100002 4200000101 4200000200" ∨
      s = "4200002101 4200100003 4200000101 4200000200"
  | 18, s => s = "4200003100 4200100000 4200000100 4200000200" ∨
      s = "4200003100 4200100001 4200000100 4200000200" ∨
      s = "4200003101 4200100002 4200000101 4200000200" ∨
      s = "4200003101 4200100003 4200000101 4200000200"
  | 19, s => s = "4200003100 4200100000 4200000100 4200000200" ∨
      s = "4200003100 4200100001 4200000100 4200000200" ∨
      s = "4200003101 4200100002 4200000101 4200000200" ∨
      s = "4200003101 4200100003 4200000101 4200000200"
  | _, _ => False

/-- The AS numbers of the routers at distance at least `d` from `edge0_0`. -/
def farAs : Nat → List Nat
  | 0 => [4200000200, 4200000100, 4200000101, 4200100000, 4200100001, 4200100002, 4200100003,
      4200000201, 4200001100, 4200001101, 4200002100, 4200002101, 4200003100, 4200003101,
      4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  | 1 => [4200000100, 4200000101, 4200100000, 4200100001, 4200100002, 4200100003,
      4200000201, 4200001100, 4200001101, 4200002100, 4200002101, 4200003100, 4200003101,
      4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  | 2 => [4200100000, 4200100001, 4200100002, 4200100003,
      4200000201, 4200001100, 4200001101, 4200002100, 4200002101, 4200003100, 4200003101,
      4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  | 3 => [4200001100, 4200001101, 4200002100, 4200002101, 4200003100, 4200003101,
      4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]
  | _ => [4200001200, 4200001201, 4200002200, 4200002201, 4200003200, 4200003201]

/-- A path that passes through no router at distance at least `d`. -/
def NoAs : List Nat → AsPath → Prop
  | [], _ => True
  | x :: xs, p => Bgp.AsPath.containsAs p x = false ∧ NoAs xs p

/-- A path that passes through no router at distance at least `d`. -/
def NoFar (d : Nat) (p : AsPath) : Prop := NoAs (farAs d) p

/-- The routes a router other than `edge0_0` may hold for the destination. -/
def Learned (v : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.nonRouting = false ∧ r.generated = false ∧
    a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    dist v ≤ a.asPath.length ∧ (a.asPath.length = dist v → Short v a.asPath.render ∧ NoFar (dist v) a.asPath) ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The routes `edge0_0` may hold for the destination: empty AS path, originated locally. -/
def Origin (r : Route) : Prop :=
  r.asPath.render = "" ∧ NoFar 0 r.asPath ∧ r.generated = false ∧
    (r.bgp = none ∨ ∃ a, r.bgp = some a ∧ a.receivedFrom = .self ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false)

/-- The interface of router `v`. -/
def P : Nat → Route → Prop
  | 12, r => Origin r
  | v, r => Learned v r

/-- A shortest route at `v`: in the interface, and as short as can be. -/
def ShortP (v : Nat) (r : Route) : Prop := P v r ∧ r.asPath.length = dist v

/-- Route `z` was received from the neighbor at `ip`. -/
def RecvFrom (ip : Ip) (z : Route) : Prop := ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

/-- The BGP links of the network, seen from the receiver: sender, receiver, session. -/
def bgpLinkSpecs : List (Nat × Nat × Bgp.Session) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.map fun l => (l.sender, r.index, l.session)

end FatTree.Plain.K4.Sol
