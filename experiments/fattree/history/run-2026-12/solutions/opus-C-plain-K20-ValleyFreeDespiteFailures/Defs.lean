import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Definitions: roles, symbolic interfaces, link tables

The routes a router may hold for the destination `dst` are given by a predicate on their
attributes (`Iface`), by the router's role in the fat tree:

| role | routers | distance `d` (AS-path length of a shortest route) |
| --- | --- | --- |
| `e00` | `edge0_0` | 0 |
| `a0` | `aggr0_*` | 1 |
| `e0` | `edge0_x`, `x ≠ 0` | 2 |
| `c` | cores | 2 |
| `a` | `aggr<p>_*`, `p ≠ 0` | 3 |
| `e` | `edge<p>_*`, `p ≠ 0` | 4 |

A route of a router other than `edge0_0` is a learned eBGP route with default weight and local
preference, an AS path of at least `d` ASes, and, when it has exactly `d`, a rendering of the
shortest-path shape (`reOf`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

inductive Role where
  | e00 | a0 | e0 | c | a | e
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "edge" then .e
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .a
  else .c

/-- The role of router `i`. -/
@[irreducible] def roleOf (i : Nat) : Role := roleOfHost (network.routers[i]!.config.hostname)

/-- The length of a shortest AS path to the destination. -/
def Role.d : Role → Nat
  | .e00 => 0 | .a0 => 1 | .e0 => 2 | .c => 2 | .a => 3 | .e => 4

def reA0 : Regex := re% "^4200000200$"
def reE0 : Regex := re% "^420000010[0-9] 4200000200$"
def reA : Regex := re% "^42001000[0-9][0-9] 420000010[0-9] 4200000200$"
def reE : Regex := re% "^42000[01][0-9]10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$"

/-- The shape of the shortest paths at a role. -/
def Role.re : Role → Regex
  | .e00 => reA0 | .a0 => reA0 | .e0 => reE0 | .c => reE0 | .a => reA | .e => reE

/-- A learned route at a router of role `ρ` (other than `edge0_0`). -/
def Learned (ρ : Role) (r : Route) (a : BgpAttrs) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    ρ.d ≤ a.asPath.length ∧ (a.asPath.length = ρ.d → Regex.find ρ.re a.asPath.render = true)

/-- The BGP routes a router of role `ρ` may hold for the destination. `edge0_0` holds only its
own route (the empty path); the others hold learned routes, whose paths have `edge0_0`'s AS. -/
def IfaceB : Role → Route → Prop
  | .e00, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ r.protocol = .bgp ∧
      r.nonRouting = true ∧ a.asPath.length = 0 ∧ a.asPath.render = "" ∧ a.receivedFrom = .self ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false
  | ρ, r => ∃ a, r.bgp = some a ∧ Learned ρ r a

/-- **The interfaces**: what a router of role `ρ` may hold for the destination. `edge0_0` also
holds its connected route, which has no BGP attributes. -/
def Iface (ρ : Role) (r : Route) : Prop :=
  match ρ with
  | .e00 => (r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false) ∨ IfaceB .e00 r
  | ρ => IfaceB ρ r

/-- What a link delivers into a router of role `ρ`, heard from address `ip`: nothing into
`edge0_0` (the path has its AS). -/
def IfaceFrom (ρ : Role) (ip : Ip) (z : Route) : Prop :=
  match ρ with
  | .e00 => False
  | ρ => ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip ∧ Learned ρ z a

/-- The label of a link: the roles of its sender and receiver. -/
structure Label where
  src : Role
  dst : Role
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The BGP links of the network. -/
@[irreducible] def allLinks : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList).map fun l =>
      { sender := l.sender, receiver := v, session := l.session,
        label := ⟨roleOf l.sender, roleOf v⟩ }

/-- **The links keep the interfaces.** -/
def keepTable : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks
  Pre l r := IfaceB l.src r
  Post l ip o := ∀ z, o = some z → IfaceFrom l.dst ip z
  Err _ _ := True


/-- **What `edge0_0` exports of its connected route** (a main-RIB route, exported directly,
`transferMain`) keeps the interfaces too. -/
def mainTable : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := (allLinks.filter (·.label.src == .e00)).map fun l => { l with main := true }
  Pre _ r := r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false
  Post l ip o := ∀ z, o = some z → IfaceFrom l.dst ip z ∧ ∃ a, z.bgp = some a ∧ a.asPath.length = l.dst.d
  Err _ _ := True
end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The links along which a shortest route moves: up from `edge0_0` to the cores, down to the
edge routers. -/
def Label.up (l : Label) : Bool :=
  (l.src == .e00 && l.dst == .a0) || (l.src == .a0 && l.dst == .c) ||
  (l.src == .a0 && l.dst == .e0) || (l.src == .c && l.dst == .a) || (l.src == .a && l.dst == .e)

/-- What a link delivers of a shortest route: a route, heard from `ip`, one AS longer. -/
def Delivers (ρ : Role) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ z.network = FatTree.dst ∧ z.nextHop = .ip ip ∧
    ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip ∧ a.asPath.length = ρ.d

/-- **The links deliver shortest routes**, without errors. -/
def shortTable : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := allLinks.filter (·.label.up)
  Pre l r := IfaceB l.src r ∧ ∃ a, r.bgp = some a ∧ a.asPath.length = l.src.d
  Post l ip o := Delivers l.dst ip o
  Err _ _ := False

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Staged

theorem keepTable_links : keepTable.links = allLinks := rfl
theorem shortTable_links : shortTable.links = allLinks.filter (·.label.up) := rfl
theorem mainTable_links :
    mainTable.links = (allLinks.filter (·.label.src == .e00)).map fun l => { l with main := true } :=
  rfl

end FatTree.Plain.K20.Sol
