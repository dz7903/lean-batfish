import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Interfaces and link conditions for the fat tree with 20 pods, policy `plain`

The routes a router may hold for the destination, by its distance (in hops) from `edge0_0`,
and the table of BGP links with what is asked of each, for `link_classes`.
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree

/-- The distance of a router from `edge0_0`, by its hostname. -/
def distOf (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- The distance of router `i`. -/
def dist (i : Nat) : Nat := distOf (network.routers[i]?.map (·.config.hostname) |>.getD "")

/-! ## Regexes on the rendering of AS paths -/

/-- Shortest paths at distance 1, 2, 3, 4. -/
def reR1 : Regex := re% "^4200000200$"
def reR2 : Regex := re% "^420000010[0-9] 4200000200$"
def reR3 : Regex := re% "^42001000[0-9][0-9] 420000010[0-9] 4200000200$"
def reR4 : Regex :=
  re% "^42000(0[1-9]|1[0-9])10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$"

/-- The rendering of a shortest path at distance `d`. -/
def PathOk (d : Nat) (s : String) : Prop :=
  if d = 1 then reR1.find s = true
  else if d = 2 then reR2.find s = true
  else if d = 3 then reR3.find s = true
  else reR4.find s = true

/-! ## Interfaces -/

/-- What `edge0_0` holds for the destination: routes without BGP attributes (its connected
route), or the route it originates. -/
def Orig (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.receivedFrom = .self ∧ a.asPath.length = 0 ∧ a.asPath.render = "" ∧
    r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false

def Iface0 (r : Route) : Prop := (r.bgp = none ∧ r.generated = false) ∨ Orig r

/-- What a router at distance `d ≥ 1` holds for the destination. -/
def IfaceD (d : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ r.protocol = .bgp ∧
    a.originMechanism = .learned ∧ r.generated = false ∧ r.nonRouting = false ∧
    d ≤ a.asPath.length ∧ Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    (a.asPath.length = d → PathOk d a.asPath.render) ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The interface of a router at distance `d`. -/
def Iface (d : Nat) (r : Route) : Prop := if d = 0 then Iface0 r else IfaceD d r

/-- The routes a router at distance `d` selects once converged: a shortest path. -/
def SelD (d : Nat) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ r.protocol = .bgp ∧
    a.originMechanism = .learned ∧ r.generated = false ∧ r.nonRouting = false ∧
    a.asPath.length = d ∧ Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧ PathOk d a.asPath.render ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

def Sel (d : Nat) (r : Route) : Prop := if d = 0 then Orig r else SelD d r

/-! ## The table of links

Labels `(du, dv, k)`: the distances of sender and receiver, and the kind of condition:
`0` the transfer keeps the receiver's interface, `1` along a shortest path it keeps the
selected routes, `2` along a shortest path it delivers a selected route; `3` and `4` are `0`
and `1` for the routes of `edge0_0`'s main RIB it would export directly. -/

abbrev Label := Nat × Nat × Nat

def Pre : Label → Route → Prop
  | (du, _, k) => fun r =>
    if k = 0 then (if du = 0 then Orig r else IfaceD du r)
    else if k = 1 ∨ k = 2 then (if du = 0 then Orig r else SelD du r)
    else r.generated = false

def Post : Label → Ip → Option Route → Prop
  | (_, dv, k) => fun ip o =>
    if k = 0 ∨ k = 3 then (∀ z, o = some z → if dv = 0 then False else
        IfaceD dv z ∧ z.bgp.map (·.receivedFrom) = some (.ip ip))
    else if k = 2 then (∃ z, o = some z ∧ SelD dv z ∧ z.nextHop = .ip ip)
    else (∀ z, o = some z → SelD dv z)

def Err : Label → String → Prop := fun _ _ => True

/-- The links of router `v`, with their labels. -/
def linksOf (v : Nat) : List (LinkSpec Label) :=
  match network.routers[v]? with
  | none => []
  | some r =>
    r.bgpLinks.toList.flatMap fun l =>
      let du := dist l.sender
      let dv := dist v
      let mk (main : Bool) (k : Nat) : LinkSpec Label :=
        { sender := l.sender, receiver := v, session := l.session, main, label := (du, dv, k) }
      [mk false 0] ++ (if du == 0 then [mk true 3] else []) ++
        (if dv == du + 1 then [mk false 1] ++ (if du == 0 then [mk true 4] else []) else [])

def table : LinkTable Label where
  net := some dst
  cfg := configAt snapshot
  links := (List.range network.size).flatMap linksOf
  Pre := Pre
  Post := Post
  Err := Err

/-- The deliveries along shortest paths (kind `2`). -/
def delOf (v : Nat) : List (LinkSpec Label) :=
  match network.routers[v]? with
  | none => []
  | some r =>
    r.bgpLinks.toList.filterMap fun l =>
      if dist v == dist l.sender + 1 then
        some { sender := l.sender, receiver := v, session := l.session, label := (dist l.sender, dist v, 2) }
      else none

def tableDel : LinkTable Label where
  net := some dst
  cfg := configAt snapshot
  links := (List.range network.size).flatMap delOf
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Plain.K20.Trial
