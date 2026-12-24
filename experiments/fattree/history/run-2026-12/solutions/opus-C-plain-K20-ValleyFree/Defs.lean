import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 20 pods, policy `plain`, for the destination `dst`

Each router has a *role*, and its interface (the routes it may hold for `dst`) is a predicate
on a route's attributes that depends on the role only.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The roles of the routers, by their distance to `edge0_0`. -/
inductive Role where
  | e00 | a0 | e0 | core | aP | eP
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "core" then .core
  else if h.startsWith "aggr" then .aP
  else .eP

/-- The role of router `i`. -/
@[irreducible] def roleOf (i : Nat) : Role := roleOfHost (network.routers[i]!).config.hostname

/-- The length of the shortest AS path to `dst` at a router of the role. -/
def Role.d : Role → Nat
  | .e00 => 0 | .a0 => 1 | .e0 => 2 | .core => 2 | .aP => 3 | .eP => 4

/-- The AS of `edge0_0`. -/
abbrev originAs : Nat := 4200000200

def reA0 : Regex := re% "^4200000200$"
def reE0 : Regex := re% "^420000010[0-9] 4200000200$"
def reAP : Regex := re% "^42001000[0-9][0-9] 420000010[0-9] 4200000200$"
def reEP : Regex := re% "^4200(00[1-9]|01[0-9])10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$"

/-- The shortest paths at a router of the role, as rendered. -/
def Role.short : Role → Regex
  | .e00 => re% "^$" | .a0 => reA0 | .e0 => reE0 | .core => reE0 | .aP => reAP | .eP => reEP

/-- No community that stops an export. -/
def Exportable (r : Route) : Prop :=
  (r.bgp.getD {}).communities.contains Bgp.noAdvertise = false ∧
    (r.bgp.getD {}).communities.contains Bgp.noExport = false

/-- The interface of a role: the routes for `dst` a router of the role may hold. -/
def Iface : Role → Route → Prop
  | .e00, r => r.generated = false ∧ r.asPath.render = "" ∧
      (r.bgp.getD {}).receivedFrom = .self ∧ (r.bgp = none → r.protocol = .connected) ∧
      (r.bgp = none ∨ r.nonRouting = true) ∧ Exportable r
  | ρ, r => r.generated = false ∧ r.nonRouting = false ∧ (r.bgp.getD {}).weight = 0 ∧
      (r.bgp.getD {}).localPreference = 100 ∧
      r.protocol = .bgp ∧ (r.bgp.getD {}).originMechanism = .learned ∧ Exportable r ∧
      Bgp.AsPath.containsAs r.asPath originAs = true ∧ ρ.d ≤ r.asPath.length ∧
      (r.asPath.length = ρ.d → Regex.find ρ.short r.asPath.render = true)

/-- Labels of the links: the roles of the sender and of the receiver. -/
abbrev Label := Role × Role

/-- The BGP links of the network, labelled by roles. -/
@[irreducible] def links : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v, session := l.session,
        label := (roleOf l.sender, roleOf v) }

@[irreducible] def cfgOf (u : Nat) : Configuration := (network.routers[u]!).config

/-- The links keep routes within the receiver's interface. -/
def keepTable : LinkTable Label where
  net := some FatTree.dst
  cfg := cfgOf
  links := links
  Pre l r := r.bgp.isSome = true ∧ Iface l.1 r
  Post l ip o := ∀ z, o = some z → Iface l.2 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip
  Err _ _ := True

/-- The links of `edge0_0` (router 300), for the routes of its main RIB that are not BGP
routes. -/
@[irreducible] def mainLinks : List (LinkSpec Label) :=
  links.filterMap fun l => if l.sender = 300 then some { l with main := true } else none

def mainTable : LinkTable Label where
  net := some FatTree.dst
  cfg := cfgOf
  links := mainLinks
  Pre l r := r.bgp = none ∧ Iface l.1 r
  Post l ip o := ∀ z, o = some z → Iface l.2 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip ∧
    z.asPath.length = l.2.d
  Err _ _ := True

/-- A link from a role at distance `d` to one at distance `d + 1`. -/
def Label.down (l : Label) : Bool := l.2.d == l.1.d + 1

/-- The links that deliver a shortest route. -/
@[irreducible] def downLinks : List (LinkSpec Label) := links.filter (·.label.down)

def deliverTable : LinkTable Label where
  net := some FatTree.dst
  cfg := cfgOf
  links := downLinks
  Pre l r := r.bgp.isSome = true ∧ Iface l.1 r ∧ r.asPath.length = l.1.d
  Post l ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ (z.bgp.getD {}).receivedFrom = .ip ip ∧
    z.asPath.length = l.2.d
  Err _ _ := False

end FatTree.Plain.K20.Sol
