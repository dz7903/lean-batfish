import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib.Smt.Staged.ClassesTactic
import LeanBatfishLib.Smt.Regexes
import LeanBatfishLib.Smt.Links

/-!
# Interfaces of the routers for the destination, and the verification conditions of the links

The routers are sorted in roles by their hostnames (`roleOf`). The routes a router may hold
for the destination are given by a predicate of its role (`PR`) on the route's attributes:
the rendering of its AS path, found by a repetition-free regex, the community `65000:1`
(`DOWN`), and a few numeric attributes. The links' conditions are proved by `link_classes`.
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The community `65000:1`, which tags routes that went down a link. -/
def DOWN : Community := .standard 4259840001

/-- The roles of the routers for the destination. -/
inductive Role
  /-- `edge0_0`, the origin. -/
  | e00
  /-- `aggr0_i`. -/
  | a0
  /-- The cores. -/
  | c
  /-- `aggr<p>_i`, `p ≠ 0`. -/
  | ap
  /-- `edge0_x`, `x ≠ 0`. -/
  | e0
  /-- `edge<p>_x`, `p ≠ 0`. -/
  | ep
  deriving DecidableEq, Lean.ToExpr, Repr, Inhabited

/-- The role of a router, by its hostname. -/
def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .e00
  else if h.startsWith "aggr0_" then .a0
  else if h.startsWith "core" then .c
  else if h.startsWith "aggr" then .ap
  else if h.startsWith "edge0_" then .e0
  else .ep

/-- The role of router `i`. -/
def roleOf (i : Nat) : Role := roleOfHost (network.routers[i]!).config.hostname

/-! ## Regexes of the AS paths -/

/-- `edge0_0`'s own route: the empty path. -/
def reE00 : Regex := re% "^$"
/-- At `aggr0_i`: from `edge0_0`. -/
def reA0 : Regex := re% "^4200000200$"
/-- At a core, or at `edge0_x`: through `aggr0_i` (drained `aggr0_1` four times). -/
def reC : Regex :=
  re% "^(420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At `aggr<p>_i`: through a core. -/
def reAp : Regex :=
  re% "^42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- At `edge<p>_x`: through `aggr<p>_i`. -/
def reEp : Regex :=
  re% "^4200(00[1-9]|01[0-9])10[0-9] 42001000[0-9][0-9] (420000010[0-9]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-! ## Interfaces -/

/-- No community that stops a route from being sent. -/
def NoStop (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The BGP routes of a role. -/
def PB : Role → Route → Prop
  | .e00, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ a.asPath.render = "" ∧
      a.communities.contains DOWN = false ∧ a.receivedFrom = .self ∧ r.metric = 0
  | .a0, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ Regex.find reA0 a.asPath.render = true ∧
      a.communities.contains DOWN = false ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false
  | .c, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ Regex.find reC a.asPath.render = true ∧
      r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false
  | .ap, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ Regex.find reAp a.asPath.render = true ∧
      a.communities.contains DOWN = true ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false
  | .e0, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ Regex.find reC a.asPath.render = true ∧
      r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false
  | .ep, r => ∃ a, r.bgp = some a ∧ r.generated = false ∧ NoStop a ∧ Regex.find reEp a.asPath.render = true ∧
      r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false

/-- The routes `edge0_0` holds for the destination that are not BGP routes. -/
def PN (r : Route) : Prop := r.bgp = none ∧ r.generated = false ∧ r.metric = 0

/-- The interface of a role. -/
def PR : Role → Route → Prop
  | .e00, r => PN r ∨ PB .e00 r
  | ro, r => PB ro r

/-! ## The links -/

/-- What is asked of a link: that it keeps routes in the receiver's interface (for BGP routes,
or for main-RIB routes of `edge0_0`), or that it delivers a route. -/
inductive Lbl
  | keep (s d : Role)
  | keepMain (s d : Role)
  | del (s d : Role)
  deriving DecidableEq, Lean.ToExpr, Repr

def Lbl.pre : Lbl → Route → Prop
  | .keep s _, r => PB s r
  | .keepMain _ _, r => PN r
  | .del s _, r => PB s r

def Lbl.post : Lbl → Ip → Option Route → Prop
  | .keep _ d, _, o => ∀ z, o = some z → PB d z
  | .keepMain _ d, _, o => ∀ z, o = some z → PB d z
  | .del _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip

def Lbl.err : Lbl → String → Prop
  | .del _ _, _ => False
  | _, _ => True

/-- The CB-edges: which roles deliver to which. -/
def delivers : Role → Role → Bool
  | .e00, .a0 | .a0, .c | .a0, .e0 | .c, .ap | .ap, .ep => true
  | _, _ => false

/-- The links of the network, each with what is asked of it. -/
def linkSpecs (keep : Bool) (r : Router) (l : BgpLink) : List (LinkSpec Lbl) :=
  let d := roleOf r.index
  let s := roleOf l.sender
  if keep then
    { sender := l.sender, receiver := r.index, session := l.session, label := .keep s d } ::
      (if s == .e00 then
        [{ sender := l.sender, receiver := r.index, session := l.session, main := true,
           label := .keepMain s d }]
      else [])
  else if delivers s d then
    [{ sender := l.sender, receiver := r.index, session := l.session, label := .del s d }]
  else []

/-- The links of the network, each with what is asked of it. -/
def linksOf (keep : Bool) : List (LinkSpec Lbl) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap (linkSpecs keep r)

/-- A table of links. -/
def tableOf (ls : List (LinkSpec Lbl)) : LinkTable Lbl where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := ls
  Pre l r := l.pre r
  Post l ip o := l.post ip o
  Err l e := l.err e

/-- The conditions that keep the interfaces. -/
def keepTable : LinkTable Lbl := tableOf (linksOf true)

/-- The conditions that deliver routes along the CB-edges. -/
def delTable : LinkTable Lbl := tableOf (linksOf false)

end FatTree.Guarded.K20.Sol
