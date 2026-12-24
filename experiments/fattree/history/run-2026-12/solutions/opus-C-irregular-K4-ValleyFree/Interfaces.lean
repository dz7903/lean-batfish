import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Links
import LeanBatfishLib.Smt.Staged.ClassesTactic

/-!
# Interfaces: the routes each router may hold for the destination

`Iface i r`: what router `i` may hold for 10.0.0.0/24, as a predicate on the route's attributes:
the rendering of its AS path (one of the paths the policies allow up to the router), its
communities (`65000:1`, `DOWN`, which a route gets when it goes down a link, and the well-known
ones that would stop it), whether it is a BGP route, and where it came from. Routers are
numbered as in `network`: `aggr<p>_<i>` is `2p + i`, `core<c>` is `8 + c`, `edge<p>_<x>` is
`12 + 2p + x`.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The BGP attributes router `i` may hold for the destination (`4259840001` is `65000:1`). -/
def Body (i : Nat) (a : BgpAttrs) : Prop :=
  match i with
  -- edge0_0: what it originates.
  | 12 => a.asPath.render = "" ∧ a.communities.contains (.standard 4259840001) = false ∧
      a.receivedFrom = .self
  -- aggr0_0, aggr0_1: from edge0_0.
  | 0 | 1 => a.asPath.render = "4200000200" ∧
      a.communities.contains (.standard 4259840001) = false
  -- core0, core1: from aggr0_0.
  | 8 | 9 => a.asPath.render = "4200000100 4200000200" ∧
      a.communities.contains (.standard 4259840001) = false
  -- core2, core3: from aggr0_1, which prepends its AS three times.
  | 10 | 11 => a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧
      a.communities.contains (.standard 4259840001) = false
  -- aggr<p>_0 of pods 1-3: down from core0 or core1.
  | 2 | 4 | 6 =>
      (a.asPath.render = "4200100000 4200000100 4200000200" ∨
        a.asPath.render = "4200100001 4200000100 4200000200") ∧
      a.communities.contains (.standard 4259840001) = true
  -- aggr<p>_1 of pods 1-3: down from core2 or core3.
  | 3 | 5 | 7 =>
      (a.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
        a.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      a.communities.contains (.standard 4259840001) = true
  -- edge0_1: down from aggr0_0 or aggr0_1.
  | 13 =>
      a.asPath.render = "4200000100 4200000200" ∨
      a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200"
  -- The edge routers of pods 1-3: down from their aggregation routers (aggr2_0 prepends once).
  | 14 | 15 =>
      a.asPath.render = "64600 4200100000 4200000100 4200000200" ∨
      a.asPath.render = "64600 4200100001 4200000100 4200000200" ∨
      a.asPath.render = "64601 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      a.asPath.render = "64601 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"
  | 16 | 17 =>
      a.asPath.render = "4200002100 4200002100 4200100000 4200000100 4200000200" ∨
      a.asPath.render = "4200002100 4200002100 4200100001 4200000100 4200000200" ∨
      a.asPath.render =
        "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      a.asPath.render =
        "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"
  | 18 | 19 =>
      a.asPath.render = "4200003100 4200100000 4200000100 4200000200" ∨
      a.asPath.render = "4200003100 4200100001 4200000100 4200000200" ∨
      a.asPath.render =
        "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      a.asPath.render =
        "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"
  | _ => False

/-- The BGP routes router `i` may hold for the destination. -/
def IfaceB (i : Nat) (r : Route) : Prop :=
  r.generated = false ∧ (i = 12 ∨ r.nonRouting = false) ∧ ∃ a, r.bgp = some a ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    Body i a

/-- The routes router `i` may hold for the destination: BGP routes of its interface, and at
`edge0_0` its connected route. -/
def Iface (i : Nat) (r : Route) : Prop :=
  IfaceB i r ∨ (i = 12 ∧ r.generated = false ∧ r.bgp = none)

end FatTree.Irregular.K4.Trial
