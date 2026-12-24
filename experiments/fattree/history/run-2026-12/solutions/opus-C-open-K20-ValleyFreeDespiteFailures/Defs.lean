import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Definitions: kinds of routers, the block, the interfaces, the tables of links

The destination 10.0.0.0/24 is the block. A router's kind is read from its hostname:

| kind | routers |
| ---: | --- |
| 0 | `edge0_0`, the origin |
| 1 | the other edge routers of pod 0 |
| 2 | the edge routers of the other pods |
| 3 | the aggregation routers of pod 0 |
| 4 | the aggregation routers of the other pods, but the second of each pod |
| 5 | the cores, but `core10` to `core19` |
| 7 | `core10` to `core19`, linked to the drained `aggr0_1` |
| 8 | the second aggregation router of the other pods, linked to `core10` to `core19` |

The interface of a kind says which routes for the destination a router of that kind may hold,
by the rendering of their AS path (a regular expression over the AS numbers of the tiers), the
length of the path, and the community `65000:1` (`DOWN`).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The kind of a router, by its hostname. -/
def kindOfHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "edge0_" then 1
  else if h.startsWith "edge" then 2
  else if h.startsWith "aggr0_" then 3
  else if h.startsWith "aggr" then (if h.endsWith "_1" then 8 else 4)
  else if h.startsWith "core1" && h.length == 6 then 7
  else 5

/-- The kind of router `u`. -/
def kindOf (u : Nat) : Nat := kindOfHost (configAt snapshot u).hostname

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == dst

/-- The community `65000:1`, which routes get when they go down a link. -/
def down : Community := .standard 4259840001

/-! ## Regexes of the renderings -/

/-- An aggregation router of pod 0, then `edge0_0`. -/
def reAO : Regex := re% "^420000010[0-9] 4200000200$"
/-- The drained `aggr0_1`, then `edge0_0`. -/
def reDO : Regex := re% "^4200000101 4200000101 4200000101 4200000101 4200000200$"
/-- A core, an aggregation router of pod 0, then `edge0_0`. -/
def reCAO : Regex := re% "^42001000[0-9][0-9] 420000010[0-9] 4200000200$"
/-- A core, the drained `aggr0_1`, then `edge0_0`. -/
def reCDO : Regex := re% "^42001000[0-9][0-9] 4200000101 4200000101 4200000101 4200000101 4200000200$"
/-- An aggregation router, a core, an aggregation router of pod 0, then `edge0_0`. -/
def reACAO : Regex := re% "^42000[01][0-9]10[0-9] 42001000[0-9][0-9] 420000010[0-9] 4200000200$"
/-- An aggregation router, a core, the drained `aggr0_1`, then `edge0_0`. -/
def reACDO : Regex :=
  re% "^42000[01][0-9]10[0-9] 42001000[0-9][0-9] 4200000101 4200000101 4200000101 4200000101 4200000200$"

/-! ## Interfaces -/

/-- A BGP route, not generated. -/
def IsBgp (r : Route) : Prop := r.bgp.isSome = true ∧ r.generated = false ∧
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The interface of each kind. -/
def Iface : Nat → Route → Prop
  | 0 => fun r => r.generated = false ∧ r.asPath.length = 0 ∧ r.asPath.render = "" ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains (.standard 4259840001) = false
  | 3 => fun r => IsBgp r ∧ r.asPath.length = 1 ∧ r.asPath.render = "4200000200" ∧
      r.communities.contains (.standard 4259840001) = false
  | 1 => fun r => IsBgp r ∧
      ((r.asPath.length = 2 ∧ reAO.find r.asPath.render = true) ∨
       (r.asPath.length = 5 ∧ reDO.find r.asPath.render = true))
  | 5 => fun r => IsBgp r ∧ r.asPath.length = 2 ∧ reAO.find r.asPath.render = true
  | 7 => fun r => IsBgp r ∧ r.asPath.length = 5 ∧ reDO.find r.asPath.render = true
  | 4 => fun r => IsBgp r ∧ r.communities.contains (.standard 4259840001) = true ∧
      r.asPath.length = 3 ∧ reCAO.find r.asPath.render = true
  | 8 => fun r => IsBgp r ∧ r.communities.contains (.standard 4259840001) = true ∧
      r.asPath.length = 6 ∧ reCDO.find r.asPath.render = true
  | _ => fun r => IsBgp r ∧
      ((r.asPath.length = 4 ∧ reACAO.find r.asPath.render = true) ∨
       (r.asPath.length = 7 ∧ reACDO.find r.asPath.render = true))

/-- The labels of links over which nothing for the destination passes. -/
def deadLabel : Nat × Nat → Bool
  | (3, 0) | (1, 3) | (2, 4) | (2, 8) | (4, 5) | (8, 7) | (5, 3) | (7, 3) => true
  | _ => false

/-- What arrives over a link with label `(ks, kr)`. -/
def Recv (lab : Nat × Nat) (z : Route) : Prop :=
  if deadLabel lab then False else Iface lab.2 z

/-- What a link sends: for main-RIB links (kind 6) the routes of `edge0_0` that are not BGP
routes, for the others the BGP routes of the sender's interface. -/
def PreOf : Nat → Route → Prop
  | 6 => fun r => Iface 0 r ∧ r.bgp = none
  | k => fun r => Iface k r ∧ r.bgp.isSome = true

/-! ## The links -/

/-- The BGP links of the network, labeled by the kinds of their sender and receiver, with a
second copy for main-RIB routes of `edge0_0`. -/
def linksOf (N : Network) : List (LinkSpec (Nat × Nat)) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let lab := (kindOf l.sender, kindOf r.index)
    let s : LinkSpec (Nat × Nat) :=
      { sender := l.sender, receiver := r.index, session := l.session, label := lab }
    if lab.1 = 0 then [s, { s with main := true, label := (6, lab.2) }] else [s]

/-- The links of the network. -/
def links : List (LinkSpec (Nat × Nat)) := linksOf network

/-- The invariant's table: what a link carries of the sender's interface fits the receiver's. -/
def invTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := configAt snapshot
  links := links
  Pre lab r := PreOf lab.1 r
  Post lab _ o := ∀ z, o = some z → Recv lab z
  Err _ _ := True

end FatTree.Open.K20.Sol
