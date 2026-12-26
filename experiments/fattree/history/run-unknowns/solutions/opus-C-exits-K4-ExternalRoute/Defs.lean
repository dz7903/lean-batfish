import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 4 pods

Routers 0–7 are the aggregation routers, 8–11 the cores, 12–19 the edge routers, and the
snapshot's configurations come in the same order. The interfaces say which routes for the
announced prefix a router may hold, as predicates on attributes. The tenants the prefix is
announced for enter as eight Booleans, `b t = decide (t ∈ S)`, so that the conditions of the
links are propositions about one route with free Booleans, for the solver.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The configuration of router `i`. -/
def cfg (i : Nat) : Configuration := snapshot.configs[i]!

/-- Link `j` of router `i`, seen from `i`. -/
def sess (i j : Nat) : Bgp.Session := network.routers[i]!.bgpLinks[j]!.session

/-- The WAN session of core `i`. -/
def wan (i : Nat) : Bgp.Session := network.routers[i]!.externalPeers[0]!.2

/-- The tenant communities `65100:1` to `65100:8` are present as the Booleans say. -/
def Ten (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (cs : CommunitySet) : Prop :=
  cs.contains (.standard 4266393601) = b1 ∧ cs.contains (.standard 4266393602) = b2 ∧
  cs.contains (.standard 4266393603) = b3 ∧ cs.contains (.standard 4266393604) = b4 ∧
  cs.contains (.standard 4266393605) = b5 ∧ cs.contains (.standard 4266393606) = b6 ∧
  cs.contains (.standard 4266393607) = b7 ∧ cs.contains (.standard 4266393608) = b8

/-- No edge router's AS is on the path. -/
def NoEdgeAs (p : AsPath) : Prop :=
  Bgp.AsPath.containsAs p 4200000200 = false ∧ Bgp.AsPath.containsAs p 4200000201 = false ∧
  Bgp.AsPath.containsAs p 4200001200 = false ∧ Bgp.AsPath.containsAs p 4200001201 = false ∧
  Bgp.AsPath.containsAs p 4200002200 = false ∧ Bgp.AsPath.containsAs p 4200002201 = false ∧
  Bgp.AsPath.containsAs p 4200003200 = false ∧ Bgp.AsPath.containsAs p 4200003201 = false

/-- No aggregation router's AS is on the path. -/
def NoAggrAs (p : AsPath) : Prop :=
  Bgp.AsPath.containsAs p 4200000100 = false ∧ Bgp.AsPath.containsAs p 4200000101 = false ∧
  Bgp.AsPath.containsAs p 4200001100 = false ∧ Bgp.AsPath.containsAs p 4200001101 = false ∧
  Bgp.AsPath.containsAs p 4200002100 = false ∧ Bgp.AsPath.containsAs p 4200002101 = false ∧
  Bgp.AsPath.containsAs p 4200003100 = false ∧ Bgp.AsPath.containsAs p 4200003101 = false

/-- A route a core may hold: learned from the WAN, so marked external (`65003:1`) and not down
(`65000:1`), without `NO_EXPORT` or `NO_ADVERTISE`, with the tenants, and no AS of the
aggregation or edge routers on its path. -/
def CoreB (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.communities.contains (.standard 4260036609) = true ∧
    a.communities.contains (.standard 4259840001) = false ∧
    a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
    Ten b1 b2 b3 b4 b5 b6 b7 b8 a.communities ∧ NoAggrAs a.asPath ∧ NoEdgeAs a.asPath

/-- A route an aggregation router may hold: from a core, so marked external and down. -/
def AggrB (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.communities.contains (.standard 4260036609) = true ∧
    a.communities.contains (.standard 4259840001) = true ∧
    a.communities.contains Bgp.noExport = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
    Ten b1 b2 b3 b4 b5 b6 b7 b8 a.communities ∧ NoEdgeAs a.asPath

/-- A route an edge router may hold: from an aggregation router, marked external and down. -/
def EdgeB (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.communities.contains (.standard 4260036609) = true ∧
    a.communities.contains (.standard 4259840001) = true ∧
    Ten b1 b2 b3 b4 b5 b6 b7 b8 a.communities

/-- The interface of router `i`, by its tier. -/
def TierB (i : Nat) (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Route → Prop :=
  if i < 8 then AggrB b1 b2 b3 b4 b5 b6 b7 b8
  else if i < 12 then CoreB b1 b2 b3 b4 b5 b6 b7 b8
  else EdgeB b1 b2 b3 b4 b5 b6 b7 b8

end FatTree.Exits.K4.Trial
