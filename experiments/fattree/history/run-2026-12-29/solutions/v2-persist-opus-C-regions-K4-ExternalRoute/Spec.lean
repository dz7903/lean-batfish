import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach

/-!
# Interfaces for the external prefix (4 regions)

A route for the external prefix enters at a gateway and only goes down: every downward link tags
it `65000:1`, every upward link refuses that tag. So the interface of a router depends on its tier
(3 gateway, 2 hub, 1 distribution, 0 branch) and on the class `t` of the announcement:

* it is a BGP route, carries `65003:1` (and `65000:1` below the gateways), and neither
  `NO_EXPORT` nor `NO_ADVERTISE`;
* its AS path is the ASes of the tiers above, one per tier, then `64500`, then ASes of no router;
* its AS path is in class `t` and in no other.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- An interface: a tier and a class. -/
structure Itf where
  tier : Nat
  cls : Nat
  deriving DecidableEq, Repr, Hashable, Lean.ToExpr

/-! ## Regexes of the classes -/

def re1 : Regex := re% "(^| )64500 (174|3257)( |$)"
def re2 : Regex := re% "(^| )64500( [0-9]+)?( [0-9]+)?$"
def re3 : Regex := re% " [0-9][0-9][0-9][0-9][0-9][0-9]+$"
def re4 : Regex := re% " (2914 6939|6939 2914)( |$)"
def re5 : Regex := re% " (6451[2-9]|645[2-9][0-9]|646[0-9][0-9]|647[0-5][0-9]|6476[0-7])$"
def re6 : Regex := re% " 7018 [0-9]"

/-- The AS path of `r` is in class `t` and no other. -/
def Cls (t : Nat) (r : Route) : Prop :=
  Regex.find re1 r.asPath.render = (t == 1) ∧ Regex.find re2 r.asPath.render = (t == 2) ∧
  Regex.find re3 r.asPath.render = (t == 3) ∧ Regex.find re4 r.asPath.render = (t == 4) ∧
  Regex.find re5 r.asPath.render = (t == 5) ∧ Regex.find re6 r.asPath.render = (t == 6)

/-! ## Languages of AS paths -/

/-- ASes of no router of the network. -/
def extAs : Re := Re.lessThan 4200000000
/-- The ASes of the gateways, hubs, distribution routers. -/
def gwAs : Re := .concat (.str "420010000") (Re.digits 0 9)
def hubAs : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "10") (Re.digits 0 9)))
def distAs : Re := .concat (.str "420000") (.concat (Re.digits 0 9) (.concat (.str "20") (Re.digits 0 9)))

def pathGw : Re := Re.path (.str "64500") extAs
def pathHub : Re := .concat gwAs (.concat (.str " ") pathGw)
def pathDist : Re := .concat hubAs (.concat (.str " ") pathHub)
def pathBr : Re := .concat distAs (.concat (.str " ") pathDist)

def pathOf : Nat → Re
  | 3 => pathGw
  | 2 => pathHub
  | 1 => pathDist
  | _ => pathBr

/-! ## Interfaces -/

def I : Itf → Route → Prop
  | ⟨k, t⟩, r =>
    r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
    r.communities.contains externalTag = true ∧
    (k < 3 → r.communities.contains downTag = true) ∧
    r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
    InRe r.asPath.render (pathOf k).lang ∧ Cls t r

/-- The prefix list `OWN` of the gateways: the network's own blocks. -/
def ownList : RouteFilterList :=
  { name := "OWN",
    lines :=
      #[{ action := LeanBatfish.LineAction.permit,
          ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
          lengthRange := { lo := 8, hi := 32 } },
        { action := LeanBatfish.LineAction.permit,
          ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
          lengthRange := { lo := 12, hi := 32 } },
        { action := LeanBatfish.LineAction.permit,
          ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
          lengthRange := { lo := 10, hi := 32 } },
        { action := LeanBatfish.LineAction.permit,
          ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
          lengthRange := { lo := 15, hi := 32 } }] }

/-- An announcement of the prefix from the WAN, in class `t`. -/
def M (t : Nat) (r : Route) : Prop :=
  r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧ r.protocol = .bgp ∧
  ownList.permits r.network = false ∧
  r.communities.contains downTag = false ∧ r.communities.contains externalTag = false ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  InRe r.asPath.render pathGw.lang ∧ Cls t r

/-! ## Topology -/

def tierOfHost (h : String) : Nat := (tier h).getD 4

def tierAt (u : Nat) : Nat := tierOfHost (configAt snapshot u).hostname

/-- The downward links, sender then receiver, closed to each class (found by running the
policies on one path of the class; the solver checks the claim). -/
def closed : Nat → List (Nat × Nat)
  | 1 => [(18,1),(19,4),(20,5),(22,11),(33,17),(35,18),(34,19),(36,20),(32,25),(38,26)]
  | 2 => [(18,0),(17,3),(19,5),(20,7),(23,10),(26,12),(26,13),(35,16),(33,18),(36,19),(38,27),(30,32),
      (30,35),(29,37)]
  | 3 => [(19,6),(22,10),(24,10),(27,14),(37,21),(35,21),(38,25),(28,32),(31,35),(31,36),(30,37),(28,37),
      (29,38),(29,39),(28,39)]
  | 4 => [(16,0),(23,9),(23,11),(27,15),(32,16),(32,17),(38,22),(36,22),(37,23),(39,26),(31,32),(31,33),
      (28,33),(30,34),(29,34),(31,39)]
  | 5 => [(17,0),(16,2),(20,4),(21,5),(20,6),(22,8),(24,9),(27,12),(27,13),(25,13),(26,14),(25,14),
      (26,15),(33,16),(35,20),(34,20),(37,22),(36,23),(39,24),(36,24),(39,25),(39,27),(29,33),(31,34)]
  | _ => [(17,1),(17,2),(18,3),(21,4),(21,6),(19,7),(23,8),(22,9),(24,11),(25,15),(32,18),(35,19),
      (34,21),(37,24),(33,27),(28,35),(28,36),(30,36),(30,38),(31,38)]

def spec : ReachSpec Itf Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6]
  itf t u := ⟨tierAt u, t⟩
  I := I
  M := M
  delivers t u v := decide (tierAt v < tierAt u) && !(closed t).contains (u, v)
  roots u := tierAt u == 3

def table : LinkTable (ReachLabel Itf Nat) := spec.table network

end Company.Regions.K4.Trial
