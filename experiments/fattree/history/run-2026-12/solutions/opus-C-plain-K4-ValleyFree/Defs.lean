import LeanBatfishLib
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# Interfaces and links of the proof

The role of a router is its distance to `edge0_0` (router 12): 0 for `edge0_0`, 1 for the
aggregation routers of pod 0 (0, 1), 2 for the cores (8–11) and `edge0_1` (13), 3 for the other
aggregation routers (2–7) and 4 for the other edge routers (14–19).
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The role of router `v`: its distance to `edge0_0`. -/
def role (v : Nat) : Nat :=
  if v = 12 then 0
  else if v < 2 then 1
  else if v < 8 then 3
  else if v < 12 then 2
  else if v = 13 then 2
  else 4

/-- The renderings of the shortest paths at each role. -/
def reA0 : Regex := re% "^4200000200$"
def reC : Regex := re% "^420000010[01] 4200000200$"
def reAp : Regex := re% "^420010000[0-3] 420000010[01] 4200000200$"
def reEp : Regex := re% "^420000[1-3]10[01] 420010000[0-3] 420000010[01] 4200000200$"

/-- A route learned over eBGP, at least `d` long, and matching `re` when exactly `d` long. -/
def Learned (d : Nat) (re : Regex) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧
    r.admin = 20 ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    d ≤ a.asPath.length ∧ (a.asPath.length = d → re.find a.asPath.render = true)

/-- A route learned over eBGP, exactly `d` long, matching `re`. -/
def Short (d : Nat) (re : Regex) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧
    r.admin = 20 ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    a.asPath.length = d ∧ re.find a.asPath.render = true

/-- `edge0_0`'s own route, originated by its `network` statement. -/
def Local (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = true ∧
    a.weight = 32768 ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    a.asPath.length = 0 ∧ a.asPath.render = "" ∧ a.receivedFrom = .self

/-- The interface of a role: the routes for the destination a router of that role may hold. -/
def P : Nat → Route → Prop
  | 0 => fun r => (r.bgp = none ∧ r.generated = false ∧ r.protocol = .connected) ∨ Local r ∨
      Learned 1 reA0 r
  | 1 => Learned 1 reA0
  | 2 => Learned 2 reC
  | 3 => Learned 3 reAp
  | _ => Learned 4 reEp

/-- The routes a router of a role selects once converged. -/
def S : Nat → Route → Prop
  | 0 => Local
  | 1 => Short 1 reA0
  | 2 => Short 2 reC
  | 3 => Short 3 reAp
  | _ => Short 4 reEp

/-- The labels of the links' conditions: `(0, a, b)` keeps the interfaces from a router of role
`a` to one of role `b` (for `edge0_0`, its learned routes); `(1, a, b)` delivers a selected
route; `(3, 0, b)` keeps the interfaces for the main-RIB routes of `edge0_0` without BGP
attributes. -/
abbrev Label := Nat × Nat × Nat

def Pre : Label → Route → Prop
  | (0, 0, _) => Learned 1 reA0
  | (0, a, _) => P a
  | (1, a, _) => S a
  | _ => fun r => r.bgp = none ∧ r.generated = false

def Post : Label → Ip → Option Route → Prop
  | (1, _, b) => fun ip o => ∃ z, o = some z ∧
      S b z ∧ z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip
  | (3, _, b) => fun ip o => ∀ z, o = some z →
      S b z ∧ z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip
  | (_, _, b) => fun ip o => ∀ z, o = some z →
      P b z ∧ z.nextHop = .ip ip ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

def Err : Label → String → Prop
  | (1, _, _) => fun _ => False
  | _ => fun _ => True

/-- The BGP links of the network, as (sender, receiver, session). -/
def bgpLinks : List (Nat × Nat × Bgp.Session) :=
  (List.range network.size).flatMap fun v =>
    ((network.routers[v]?.map (·.bgpLinks.toList)).getD []).map fun l => (l.sender, v, l.session)

def linkSpecs : List (LinkSpec Label) :=
  bgpLinks.flatMap fun (u, v, s) =>
    [{ sender := u, receiver := v, session := s, label := (0, role u, role v) }] ++
    (if u = 12 then [{ sender := u, receiver := v, session := s, main := true,
                       label := (3, role u, role v) }] else []) ++
    (if role u + 1 = role v then [{ sender := u, receiver := v, session := s,
                                     label := (1, role u, role v) }] else [])

def table : LinkTable Label where
  net := some dst
  cfg := configAt snapshot
  links := linkSpecs
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Plain.K4.Trial
