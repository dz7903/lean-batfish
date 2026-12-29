import experiments.fattree.spec.paths.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# The invariant and the stages of the proof

* `Good t r`: a route for the announced prefix as the fabric carries it: it has the WAN's
  mark, its AS path is `<fabric ASes> 64500 <ASes outside the fabric>` and of class `t` only,
  and it is a routing BGP route.
* `Inv`: every route a router holds for the prefix is good (kept by every update).
* `Post`: what any update gives, whatever it reads: the next hops of the router's neighbors
  resolve, and its best paths for the prefix are active in its main RIB.
* `Has`: the router selects a route for the prefix.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

/-- An AS path of the shape the fabric carries: fabric ASes, then the WAN's 64500, then ASes
outside the fabric. -/
def Shaped (path : AsPath) : Prop :=
  ∃ pre asns : List Nat, path = ((pre ++ 64500 :: asns).map AsSet.single).toArray ∧
    (∀ a ∈ pre, 4200000000 ≤ a ∧ a < 10000000000) ∧ ∀ a ∈ asns, 0 < a ∧ a < 4200000000

/-- A route for the announced prefix as the fabric carries it. -/
def Good (t : Nat) (r : Route) : Prop :=
  (communitiesOf r).contains externalTag = true ∧ OfClass t r ∧ Shaped r.asPath ∧
    r.nonRouting = false ∧ r.protocol = .bgp ∧ r.bgp.isSome ∧ r.generated = false

/-- Router `i` is an aggregation router. -/
def IsAggr (i : Fin network.size) : Prop := tier (hostOf network i) = some 1

/-- What a router of each tier holds: no `NO_EXPORT` or `NO_ADVERTISE`; a core, routes from the WAN
(no fabric AS on the path); an aggregation router, routes marked as gone down, from a core (the
core's AS, then the WAN's); an edge router, routes marked as gone down. -/
def Held (i : Fin network.size) (r : Route) : Prop :=
  (communitiesOf r).contains Bgp.noExport = false ∧ (communitiesOf r).contains Bgp.noAdvertise = false ∧
  (IsCore network i → ∃ asns : List Nat, r.asPath = ((64500 :: asns).map AsSet.single).toArray ∧
    ∀ a ∈ asns, a < 4200000000) ∧
  (IsAggr i → (communitiesOf r).contains downTag = true ∧ ∃ c asns,
    r.asPath = ((c :: 64500 :: asns).map AsSet.single).toArray ∧ 4200100000 ≤ c ∧ c < 4200100004 ∧
    ∀ a ∈ asns, a < 4200000000) ∧
  (IsEdge network i → (communitiesOf r).contains downTag = true)

/-- Every route router `i` holds for `p` is good, and as its tier holds. -/
def Inv (p : Prefix) (t : Nat) (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, r.network = p → Good t r ∧ Held i r) ∧
  (∀ r ∈ x.bgpBest, r.network = p → Good t r ∧ Held i r) ∧
  (∀ r ∈ x.main, r.network = p → Good t r ∧ Held i r)

/-- What every update gives. -/
def Post (p : Prefix) (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgpBest, r.network = p → (Rib.ofRoutes x.main).isActive r = true) ∧
  (∀ l ∈ network.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ e ∈ network.routers[i].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true)

/-- The router selects a route for `p`. -/
def Has (p : Prefix) (x : RouterState) : Prop := ∃ r, Selects x p r

end FatTree.Paths.K4.Trial
