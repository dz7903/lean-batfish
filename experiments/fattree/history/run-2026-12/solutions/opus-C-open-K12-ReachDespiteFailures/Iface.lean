import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 12 pods, policy `open`, for the destination `10.0.0.0/24`

The routers have one of six roles (`Role`), by hostname: `edge0_0`, the other edge routers of
pod 0, the aggregation routers of pod 0, the cores, the other aggregation routers and the other
edge routers. The routes a router may hold for the destination are given by a predicate on
their attributes (`Iface`), one per role.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The block: the destination prefix only. -/
def block (p : Prefix) : Bool := p == dst

inductive Role | e00 | e0 | a0 | c | a | e
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of a router, by its hostname. -/
def roleOf (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "edge0_" then .e0
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .c
  else if h.startsWith "aggr" then .a
  else .e

/-- The community `65000:1` that marks routes that went down a link. -/
def down : Community := .standard 4259840001

/-- Paths that end at `edge0_0`, as `FromOrigin` reads them. -/
def reOrigin : Regex := re% "(^| )4200000200$"
/-- The path of a route of an aggregation router of pod 0. -/
def reA0 : Regex := re% "^4200000200$"
/-- The path of a route of a core. -/
def reC : Regex := re% "^(420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- The path of a route of an aggregation router of another pod. -/
def reA : Regex :=
  re% "^42001000[0-3][0-9] (420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The route carries neither `no-advertise` nor `no-export`. -/
def Wellknown (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- What is asked of the BGP attributes of a route, by role. -/
def AttrOk : Role → BgpAttrs → Prop
  | .e00 => fun a => a.asPath.render = "" ∧ a.communities.contains down = false
  | .e0 => fun a => Regex.find reOrigin a.asPath.render = true
  | .a0 => fun a => Regex.find reOrigin a.asPath.render = true ∧ Regex.find reA0 a.asPath.render = true ∧ a.communities.contains down = false
  | .c => fun a => Regex.find reOrigin a.asPath.render = true ∧ Regex.find reC a.asPath.render = true ∧ a.communities.contains down = false
  | .a => fun a => Regex.find reOrigin a.asPath.render = true ∧ Regex.find reA a.asPath.render = true ∧ a.communities.contains down = true
  | .e => fun a => Regex.find reOrigin a.asPath.render = true

/-- The BGP routes a router of each role may hold for the destination. -/
def BgpIface : Role → Route → Prop
  | .e00 => fun r => r.generated = false ∧ r.admin = 20 ∧ ∃ a, r.bgp = some a ∧ Wellknown a ∧ AttrOk .e00 a
  | ro => fun r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ Wellknown a ∧ AttrOk ro a

/-- The routes of its main RIB that `edge0_0` exports directly: its connected route. -/
def MainIface (r : Route) : Prop := r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false

/-- **The interfaces**: the routes a router of each role may hold for the destination. -/
def Iface : Role → Route → Prop
  | .e00 => fun r => MainIface r ∨ BgpIface .e00 r
  | ro => BgpIface ro

def roleAt (u : Nat) : Role := roleOf (network.routers[u]!).config.hostname

/-- The configuration of router `u`. -/
def cfgAt (u : Nat) : Configuration := (network.routers[u]!).config

/-- A label of a link: the roles of its sender and receiver, and whether it is about the
main-RIB routes the sender exports directly. -/
abbrev Label := Role × Role × Bool

/-- The links of the network, each with the roles of its sender and receiver; with the links
from `edge0_0` once more, for the main-RIB routes it exports directly. -/
def allLinks : List (Staged.LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.flatMap fun l =>
      let spec : Staged.LinkSpec Label :=
        { sender := l.sender, receiver := v, session := l.session
          label := (roleAt l.sender, roleAt v, false) }
      if roleAt l.sender == .e00 then
        [spec, { spec with main := true, label := (roleAt l.sender, roleAt v, true) }]
      else [spec]

/-- What the table of the invariant assumes of a route the sender holds. -/
def PreOf : Label → Route → Prop
  | (s, _, false) => BgpIface s
  | (_, _, true) => MainIface

/-- The table of the invariant: a route of the sender's interface, sent, is a BGP route of the
receiver's interface. -/
def invTable : Staged.LinkTable Label where
  net := some dst
  cfg := cfgAt
  links := allLinks
  Pre := PreOf
  Post lab _ o := ∀ z, o = some z → BgpIface lab.2.1 z
  Err _ _ := True

end FatTree.Open.K12.Trial

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The links along which the destination is learned: down from `edge0_0` to the
aggregation routers of pod 0, up to the cores, down to the other pods and their edge routers,
and from the aggregation routers of pod 0 to the other edge routers of pod 0. -/
def carries : Role × Role → Bool
  | (.e00, .a0) | (.a0, .c) | (.c, .a) | (.a, .e) | (.a0, .e0) => true
  | _ => false

def delivLinks : List (Staged.LinkSpec Label) :=
  allLinks.filter fun l => !l.main && carries (l.label.1, l.label.2.1)

/-- The table of delivery: a route of the sender's interface reaches the receiver, with the
next hop it hears the sender from. -/
def delivTable : Staged.LinkTable Label where
  net := some dst
  cfg := cfgAt
  links := delivLinks
  Pre := PreOf
  Post _ ip o := ∃ z, o = some z ∧ z.network = dst ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Open.K12.Trial
