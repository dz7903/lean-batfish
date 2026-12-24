import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import LeanBatfishLib

/-!
# Definitions: roles of the routers, interfaces, the table of links

The routers of the fat tree, seen from the destination `dst` (the server subnet of `edge0_0`),
fall into six roles, each at a BGP distance `dist` from `edge0_0`. The interfaces (`Iface`) say
which routes for `dst` a router of each role may hold, by their attributes.
-/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The roles of the routers. -/
inductive Role where
  | e00 | a0 | e0 | c | ap | ep
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "core" then .c
  else if h.startsWith "aggr" then .ap
  else .ep

/-- The role of router `v`, by the snapshot's configuration. -/
def role (v : Nat) : Role := roleOfHost (snapshot.configs[v]!).hostname

/-- The length of the shortest AS path from `edge0_0` to a router of each role. -/
def dist : Role → Nat
  | .e00 => 0 | .a0 => 1 | .e0 => 2 | .c => 2 | .ap => 3 | .ep => 4

/-- Paths that start at `edge0_0`. -/
def reOrig : Regex := re% "(^| )4200000200$"
/-- The shapes of the shortest paths, by role. -/
def reA0 : Regex := re% "^4200000200$"
def reE0 : Regex := re% "^420000010[0-5] 4200000200$"
def reAp : Regex := re% "^42001000([0-2][0-9]|3[0-5]) 420000010[0-5] 4200000200$"
def reEp : Regex :=
  re% "^42000(0[1-9]|1[01])10[0-5] 42001000([0-2][0-9]|3[0-5]) 420000010[0-5] 4200000200$"

def shape : Role → Regex
  | .e00 => reA0 | .a0 => reA0 | .e0 => reE0 | .c => reE0 | .ap => reAp | .ep => reEp

/-- The length of a route's AS path. -/
abbrev len (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- The routes for `dst` a router other than `edge0_0` may hold, at distance `d`, with the
shortest ones of shape `re`. -/
def Learned (d : Nat) (re : Regex) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
    r.protocol = .bgp ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false ∧
    r.generated = false ∧ a.originMechanism = .learned ∧ d ≤ a.asPath.length ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    Regex.find reOrig a.asPath.render = true ∧
    (a.asPath.length = d → Regex.find re a.asPath.render = true)

/-- The routes for `dst` a router of role `ρ` may hold. `edge0_0` holds its connected route,
the route it originates, and possibly routes back from its neighbors, which are longer. -/
def Iface : Role → Route → Prop
  | .e00, r => (r.bgp = none → r.generated = false ∧ r.metric = 0) ∧
    ∀ a, r.bgp = some a → r.generated = false ∧ r.metric = 0 ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
      ((a.asPath.render = "" ∧ a.weight = 32768 ∧ a.receivedFrom = .self ∧ r.nonRouting = true) ∨
       (a.weight = 0 ∧ a.localPreference = 100 ∧ 2 ≤ a.asPath.length ∧ r.admin = 20 ∧
        a.receivedFrom ≠ .self ∧ a.originMechanism = .learned ∧
        Regex.find reOrig a.asPath.render = true))
  | ρ, r => Learned (dist ρ) (shape ρ) r

/-- The labels of the links: whether the condition is that the link keeps routes within the
interfaces, or that it delivers a shortest route; and the roles of sender and receiver. -/
structure Label where
  deliver : Bool
  main : Bool := false
  src : Role
  dst : Role
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- What the sender holds, for each kind of condition. -/
def Pre (κ : Label) (r : Route) : Prop :=
  if κ.main then r.bgp = none ∧ r.generated = false ∧ r.metric = 0
  else if κ.deliver then Iface κ.src r ∧ ∃ a, r.bgp = some a ∧ a.asPath.length ≤ dist κ.src
  else Iface κ.src r ∧ ∃ a, r.bgp = some a

/-- What the receiver gets. -/
def Post (κ : Label) (ip : Ip) (o : Option Route) : Prop :=
  if κ.deliver then
    ∃ z, o = some z ∧ Iface κ.dst z ∧ z.nextHop = .ip ip ∧
      ∃ a, z.bgp = some a ∧ a.asPath.length ≤ dist κ.dst ∧ a.receivedFrom = .ip ip
  else ∀ z, o = some z → Iface κ.dst z ∧
    ∃ a, z.bgp = some a ∧ (κ.main = true → a.asPath.length ≤ dist κ.dst) ∧ a.receivedFrom = .ip ip

def Err (κ : Label) (_ : String) : Prop := κ.deliver = false

/-- The links of the network, each with the conditions asked of it. -/
def links : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    (if h : v < network.size then (network.routers[v]'h).bgpLinks.toList else []).flatMap fun l =>
      let κ : Label := { deliver := false, src := role l.sender, dst := role v }
      let keep : LinkSpec Label := { sender := l.sender, receiver := v, session := l.session, label := κ }
      [keep] ++
      (if dist (role v) = dist (role l.sender) + 1 then
        [{ keep with label := { κ with deliver := true } }] else []) ++
      (if role l.sender = .e00 then
        [{ keep with main := true, label := { κ with main := true } }] else [])

def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := links
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Plain.K12.Proof

namespace FatTree.Plain.K12.Proof
open LeanBatfish LeanBatfish.Staged
/-- A part of the table, for experiments. -/
def tableOf (f : Label → Bool) : LinkTable Label := { table with links := links.filter (f ·.label) }
end FatTree.Plain.K12.Proof
