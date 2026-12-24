import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Definitions: distances, interfaces, link tables

The routes for the destination `dst` (10.0.0.0/24 of `edge0_0`) that each router may hold are
described by predicates on their attributes, by the router's BGP distance `d` from `edge0_0`
in the fat tree: 0 for `edge0_0`, 1 for the aggregation routers of pod 0, 2 for the other edge
routers of pod 0 and the cores, 3 for the other aggregation routers, 4 for the other edge
routers.
-/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## Distances -/

/-- The distance of a router from `edge0_0`, by its hostname. -/
def hostD (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "core" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- The distance of router `i`. -/
@[irreducible] def dist (i : Nat) : Nat := hostD (network.routers[i]!.config.hostname)

/-! ## Regexes on AS-path renderings -/

def re0 : Regex := re% "^$"
def re1 : Regex := re% "^4200000200$"
def re2 : Regex := re% "^42000001[0-9][0-9] 4200000200$"
def re3 : Regex := re% "^42001000[0-9][0-9] 42000001[0-9][0-9] 4200000200$"
def re4 : Regex := re% "^42000[0-9][0-9]1[0-9][0-9] 42001000[0-9][0-9] 42000001[0-9][0-9] 4200000200$"

/-- The shortest paths at distance `d`. -/
def reD : Nat → Regex
  | 0 => re0
  | 1 => re1
  | 2 => re2
  | 3 => re3
  | _ => re4

/-! ## Interfaces -/

/-- The AS-path length of a route, as best-path selection reads it. -/
def len (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- Where a route was received from. -/
def rf (r : Route) : Option ReceivedFrom := r.bgp.map (·.receivedFrom)

/-- `edge0_0`: its connected route, or its own BGP route, with an empty path. -/
def P0 (r : Route) : Prop :=
  r.generated = false ∧ ∀ a, r.bgp = some a → a.asPath.render = "" ∧ a.asPath.length = 0 ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- A router at distance `d ≥ 1`: a learned eBGP route whose path goes through `edge0_0`, at least
`d` long, and a shortest path of the fat tree when exactly `d` long. -/
def Cd (d : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ r.protocol = .bgp ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    d ≤ a.asPath.length ∧ Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    (a.asPath.length = d → (reD d).find a.asPath.render = true)

/-- What a link of the tree delivers to a router at distance `d`: a shortest path. -/
def Deliv (d : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.generated = false ∧ r.protocol = .bgp ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    a.asPath.length = d ∧ Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    (reD d).find a.asPath.render = true

/-- The interface of a router at distance `d`. -/
def Iface (d : Nat) (r : Route) : Prop := if d = 0 then P0 r else Cd d r

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

end FatTree.Plain.K12.Trial

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## Link tables -/

/-- Every BGP link of the network, labeled by the distances of its two routers. -/
def allSpecs : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.flatMap fun v => v.bgpLinks.toList.map fun l =>
    { sender := l.sender, receiver := v.index, session := l.session
      label := (dist l.sender, dist v.index) }

/-- The link of router `v` from its parent in the tree of shortest paths: its first neighbor
one step closer to `edge0_0`. -/
def parentLink (v : Router) : Option BgpLink :=
  v.bgpLinks.find? fun l => dist l.sender + 1 == dist v.index

/-- The links of the tree. -/
def treeSpecs : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.filterMap fun v => (parentLink v).map fun l =>
    { sender := l.sender, receiver := v.index, session := l.session
      label := (dist l.sender, dist v.index) }

/-- The links from `edge0_0`, for the routes of its main RIB. -/
def mainSpecs : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.flatMap fun v => (v.bgpLinks.toList.filter (dist ·.sender == 0)).map
    fun l => { sender := l.sender, receiver := v.index, session := l.session, main := true
               label := (0, dist v.index) }

/-- What every link keeps: the receiver's interface. -/
def table0 : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allSpecs
  Pre l r := Iface l.1 r ∧ ∃ a, r.bgp = some a
  Post l ip o := ∀ z, o = some z → Iface l.2 z ∧ rf z = some (.ip ip)
  Err _ _ := True

/-- What a tree link delivers: a shortest path. -/
def table1 : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := treeSpecs
  Pre l r := Iface l.1 r ∧ len r = l.1 ∧
    (if l.1 = 0 then True else (reD l.1).find (r.bgp.getD {}).asPath.render = true) ∧
    ∃ a, r.bgp = some a
  Post l ip o := ∃ z, o = some z ∧ Deliv l.2 z ∧ rf z = some (.ip ip) ∧ z.nextHop = .ip ip
  Err _ _ := False

/-- What `edge0_0` sends of its main RIB. -/
def table2 : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := mainSpecs
  Pre _ r := r.bgp = none ∧ r.generated = false
  Post l ip o := ∀ z, o = some z → Iface l.2 z ∧ len z = l.2 ∧ rf z = some (.ip ip)
  Err _ _ := True

end FatTree.Plain.K12.Trial
