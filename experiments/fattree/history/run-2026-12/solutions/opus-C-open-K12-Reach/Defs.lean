import Lean.Elab.Deriving.ToExpr
import Crush.Frontend.Tactic
import LeanBatfishLib.Smt.Staged.ClassesTactic
import LeanBatfishLib.Smt.Links
import LeanBatfishLib.Smt.Regexes
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOrigin

/-!
# Interfaces of the fat tree with 12 pods, policy `open`, for the destination `dst`

The routers fall in five roles, by hostname: `edge0_0` (which originates `dst`), the other
edge routers, the aggregation routers of pod 0, the other aggregation routers, and the cores.
The routes a router may hold for `dst` are given by a predicate on their attributes for its
role (`Iface`): the rendering of their AS path (a literal, or a regex), whether they carry the
community `65000:1` (routes that went down a link), and that they are BGP routes.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The roles of the routers. -/
inductive Role
  | e00 | edge | a0 | aggr | core
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge" then .edge
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "aggr" then .aggr
  else .core

def roleOf (i : Nat) : Role := roleOfHost (network.routers[i]!).config.hostname

/-- The community of routes that went down a link, `65000:1`. -/
def down : Community := .standard 4259840001

/-- The paths cores hold: through an aggregation router of pod 0 (drained `aggr0_1` prepends
its AS three more times) from `edge0_0`. -/
def reCore : Regex := re% "^42000001[0-9][0-9]( 4200000101)* 4200000200$"

/-- The paths the aggregation routers of the other pods hold: from a core. -/
def reAggr : Regex := re% "^42001000[0-9][0-9] 42000001[0-9][0-9]( 4200000101)* 4200000200$"

/-- The paths that end at `edge0_0` (`FromOrigin`). -/
def reOrig : Regex := re% "(^| )4200000200$"

/-- The well-known communities that stop a route from being exported are absent. -/
def Exportable (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The routes for `dst` a router of each role may hold. `edge0_0` holds its connected route
and the route it originates from it, which stays out of the main RIB. -/
def Iface : Role → Route → Prop
  | .e00, r => r.asPath.render = "" ∧ r.generated = false ∧ r.communities.contains down = false ∧
      Exportable r ∧
      (r.bgp.isSome = true → r.nonRouting = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∧
      (r.bgp.isSome = false → r.protocol = .connected)
  | .a0, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
      r.asPath.render = "4200000200" ∧ r.communities.contains down = false ∧ Exportable r ∧
      reOrig.find r.asPath.render = true
  | .core, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
      reCore.find r.asPath.render = true ∧ r.communities.contains down = false ∧ Exportable r ∧
      reOrig.find r.asPath.render = true
  | .aggr, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
      reAggr.find r.asPath.render = true ∧ r.communities.contains down = true ∧ Exportable r ∧
      reOrig.find r.asPath.render = true
  | .edge, r => r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
      reOrig.find r.asPath.render = true

/-- Whether the CB-graph needs the link from a router of role `s` to one of role `d` to deliver
a route for `dst`. -/
def deliverRoles : Role → Role → Bool
  | .e00, .a0 | .a0, .edge | .a0, .core | .core, .aggr | .aggr, .edge => true
  | _, _ => false

/-- The label of a link: the roles of its sender and its receiver, and whether it must deliver a
route. -/
abbrev Label := Role × Role × Bool

def Post : Label → Ip → Option Route → Prop
  | (_, d, dl), ip, o => (∀ z, o = some z → Iface d z ∧ z.bgp.isSome = true) ∧
      (dl = true → ∃ z, o = some z ∧ z.nextHop = .ip ip)

/-- The links of the network, from the receivers' sessions; and for the links from `edge0_0`,
whose interface has non-BGP routes, the export of main-RIB routes too. -/
def links : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun i =>
    (network.routers[i]!).bgpLinks.toList.flatMap fun l =>
      let s := roleOf l.sender
      let d := roleOf i
      { sender := l.sender, receiver := i, session := l.session, label := (s, d, deliverRoles s d) } ::
      (if s == .e00 then
        [{ sender := l.sender, receiver := i, session := l.session, main := true,
           label := (s, d, false) }]
      else [])

def table : LinkTable Label where
  net := some dst
  cfg u := (network.routers[u]!).config
  links := links
  Pre l r := Iface l.1 r ∧ (l.2.2 = true → r.bgp.isSome = true)
  Post := Post
  Err _ _ := False

end FatTree.Open.K12.Trial
