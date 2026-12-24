import LeanBatfishLib
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Interfaces of the routers for the destination 10.0.0.0/24

The routes a router may hold for the destination, by the rendering of their AS paths and by the
community `65000:1` that marks a route sent down a link. Router indices: `aggr<p>_<i>` is
`2p + i`, `core<c>` is `8 + c`, `edge<p>_<x>` is `12 + 2p + x`.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The destination, 10.0.0.0/24. -/
def dstP : Prefix := ⟨⟨167772160⟩, 24⟩

/-- The community 65000:1 that marks a route that went down a link. -/
def down : Community := .standard 4259840001

/-- No community that stops a route from being sent on. -/
def noStop (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- `edge0_0`: its own routes. -/
def pE00 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧ r.asPath.render = "" ∧ r.communities.contains down = false

/-- `aggr0_0`, `aggr0_1`: from `edge0_0`. -/
def pAggr0 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧ r.asPath.render = "4200000200" ∧ r.communities.contains down = false

/-- `core0`, `core1`: from `aggr0_0`. -/
def pCoreL (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧ r.asPath.render = "4200000100 4200000200" ∧
    r.communities.contains down = false

/-- `core2`, `core3`: from `aggr0_1`, which is drained. -/
def pCoreR (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧
    r.communities.contains down = false

/-- `aggr<p>_0`, `p ≠ 0`: from `core0` or `core1`. -/
def pAggrL (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200100001 4200000100 4200000200") ∧
    r.communities.contains down = true

/-- `aggr<p>_1`, `p ≠ 0`: from `core2` or `core3`. -/
def pAggrR (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
    r.communities.contains down = true

/-- `edge0_1`: from `aggr0_0` or `aggr0_1`. -/
def pE01 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200000100 4200000200" ∨
      r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200")

/-- The edge routers of pod 1. -/
def pEdge1 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200001100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200001100 4200100001 4200000100 4200000200" ∨
      r.asPath.render =
        "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render =
        "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200")

/-- The edge routers of pod 2. -/
def pEdge2 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200002100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200002100 4200100001 4200000100 4200000200" ∨
      r.asPath.render =
        "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render =
        "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200")

/-- The edge routers of pod 3. -/
def pEdge3 (r : Route) : Prop :=
  r.generated = false ∧ noStop r ∧
    (r.asPath.render = "4200003100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200003100 4200100001 4200000100 4200000200" ∨
      r.asPath.render =
        "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render =
        "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200")

/-- The routes router `i` may hold for the destination. -/
def P : Nat → Route → Prop
  | 0 => pAggr0 | 1 => pAggr0
  | 2 => pAggrL | 4 => pAggrL | 6 => pAggrL
  | 3 => pAggrR | 5 => pAggrR | 7 => pAggrR
  | 8 => pCoreL | 9 => pCoreL | 10 => pCoreR | 11 => pCoreR
  | 12 => pE00 | 13 => pE01
  | 14 => pEdge1 | 15 => pEdge1 | 16 => pEdge2 | 17 => pEdge2 | 18 => pEdge3 | 19 => pEdge3
  | _ => fun _ => False

end FatTree.Open.K4.Sol
