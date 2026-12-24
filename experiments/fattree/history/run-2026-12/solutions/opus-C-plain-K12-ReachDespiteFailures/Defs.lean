import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# Definitions: distances, symbolic interfaces, link tables
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- Distance (in hops) of a router from `edge0_0`, by its hostname. -/
def distOfHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "core" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- The distance of router `u` (by index). -/
def dist (u : Nat) : Nat := distOfHost (network.routers[u]!).config.hostname

/-- AS paths of one AS: the origin. -/
def R1 : Regex := re% "^4200000200$"
/-- Two ASes: an aggregation router of pod 0 (or the origin), then the origin. -/
def R2 : Regex := re% "^(4200000200|420000010[0-5]) 4200000200$"
/-- Three ASes: a router within distance 2, one within distance 1, the origin. -/
def R3 : Regex :=
  re% "^(4200000[12][0-9][0-9]|42001[0-9][0-9][0-9][0-9][0-9]) (4200000200|420000010[0-5]) 4200000200$"

/-- The BGP routes a router at distance `d` may hold for the destination: eBGP-like attributes,
at least `d` ASes, learned when not empty, and the short paths through routers closer to the
origin. -/
def IfaceB (d : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.localPreference = 100 ∧ r.protocol = .bgp ∧
    r.generated = false ∧ d ≤ a.asPath.length ∧
    (a.asPath.length = 0 → a.asPath.render = "") ∧
    (1 ≤ a.asPath.length → a.weight = 0 ∧ a.originMechanism = .learned) ∧
    (a.asPath.length = 1 → Regex.find R1 a.asPath.render = true) ∧
    (a.asPath.length = 2 → Regex.find R2 a.asPath.render = true) ∧
    (a.asPath.length = 3 → Regex.find R3 a.asPath.render = true) ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The routes a router at distance `d` may hold for the destination: BGP routes of `IfaceB`, and
at the origin its connected route. -/
def Iface (d : Nat) (r : Route) : Prop :=
  (r.bgp = none ∧ r.generated = false ∧ d = 0) ∨ IfaceB d r

/-- The configuration of router `u`. -/
def cfg (u : Nat) : Configuration := (network.routers[u]!).config


/-- The tag of a sender in a label: its index when it is within distance 1 of the origin, so that
the links of those few routers form classes of their own, with their AS numbers written out. -/
def senderTag (u : Nat) : Nat := if dist u ≤ 1 then u else 0

/-- The BGP links of the network, labelled by the distances of sender and receiver; the links
from the origin also for its main-RIB route. -/
def invLinks : List (LinkSpec (Nat × Nat × Bool × Nat)) :=
  network.routers.toList.flatMap fun v => v.bgpLinks.toList.flatMap fun l =>
    { sender := l.sender, receiver := v.index, session := l.session,
      label := (dist l.sender, dist v.index, false, senderTag l.sender) } ::
    (if dist l.sender = 0 then
      [{ sender := l.sender, receiver := v.index, session := l.session, main := true,
         label := (dist l.sender, dist v.index, true, senderTag l.sender) }] else [])

/-- What every link keeps: the receiver's interface, and where the route comes from. -/
def invTable : LinkTable (Nat × Nat × Bool × Nat) where
  net := some FatTree.dst
  cfg := cfg
  links := invLinks
  Pre lab r := if lab.2.2.1 then r.bgp = none ∧ r.generated = false else IfaceB lab.1 r
  Post lab ip o := ∀ z, o = some z → IfaceB lab.2.1 z ∧
    (∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip) ∧ z.nextHop = .ip ip
  Err _ _ := True

/-- The links that lead one hop further from the origin. -/
def delLinks : List (LinkSpec (Nat × Nat × Bool × Nat)) :=
  invLinks.filter fun l => l.label.2.1 == l.label.1 + 1

/-- What a link one hop further from the origin delivers: a route from a short route, one AS
longer. -/
def delTable : LinkTable (Nat × Nat × Bool × Nat) where
  net := some FatTree.dst
  cfg := cfg
  links := delLinks
  Pre lab r := if lab.2.2.1 then r.bgp = none ∧ r.generated = false
    else IfaceB lab.1 r ∧ ∃ a, r.bgp = some a ∧ a.asPath.length ≤ lab.1
  Post lab _ o := (lab.2.2.1 = false → ∃ z, o = some z) ∧
    ∀ z, o = some z → ∃ a, z.bgp = some a ∧ a.asPath.length ≤ lab.2.1
  Err lab _ := lab.2.2.1 = true

end FatTree.Plain.K12.Sol
