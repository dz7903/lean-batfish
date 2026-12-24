import Crush.Frontend.Tactic
import LeanBatfishLib
import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures

/-!
# Interfaces and link tables for the fat tree with 20 pods, policy `open`

The block is the destination `dst` alone. The routes a router may hold for it are given by
its role (`roleOf`): `edge0_0` (0), the other edge routers (1), the aggregation routers of pod
0 (2), those of the other pods (3), and the cores (4).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The community `65000:1` (`DOWN`): the route went down a link. -/
def DOWN : Community := .standard 4259840001

/-- `FromOrigin`'s regex. -/
def reOrig : Regex := re% "(^| )4200000200$"
/-- Paths at a core: through aggregation routers of pod 0, from `edge0_0`. -/
def reC : Regex :=
  re% "^(42000001[0-9][0-9] 4200000200|4200000101 4200000101 4200000101 4200000101 4200000200)$"
/-- Paths at an aggregation router of another pod: from a core. -/
def reAP : Regex :=
  re% "^42001000[0-9][0-9] (42000001[0-9][0-9] 4200000200|4200000101 4200000101 4200000101 4200000101 4200000200)$"

/-- The role of router `i`, by its hostname. -/
def roleOfHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "edge" then 1
  else if h.startsWith "aggr0_" then 2
  else if h.startsWith "aggr" then 3
  else 4

def roleOf (i : Nat) : Nat := roleOfHost ((network.routers[i]?.map (·.config.hostname)).getD "")

/-- The route was originated by `edge0_0`, as `FromOrigin` says. -/
def Orig (r : Route) : Prop := r.asPath.render = "" ∨ reOrig.find r.asPath.render = true

/-- The route has neither of the well-known communities that stop its export. -/
def Exportable (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The routes for the destination of each role. -/
def RoleP : Nat → Route → Prop
  | 0 => fun r => r.asPath.render = "" ∧ r.communities.contains DOWN = false ∧
      (r.protocol = .connected ∨ r.bgp.isSome = true) ∧ r.generated = false ∧ ∀ a, r.bgp = some a → a.receivedFrom = .self
  | 1 => fun r => reOrig.find r.asPath.render = true ∧ r.nonRouting = false ∧ r.isBgpRoute = true
  | 2 => fun r => r.asPath.render = "4200000200" ∧ reOrig.find r.asPath.render = true ∧ r.communities.contains DOWN = false ∧
      r.nonRouting = false ∧ r.isBgpRoute = true
  | 3 => fun r => reAP.find r.asPath.render = true ∧ reOrig.find r.asPath.render = true ∧ r.communities.contains DOWN = true ∧
      r.nonRouting = false ∧ r.isBgpRoute = true
  | _ => fun r => reC.find r.asPath.render = true ∧ reOrig.find r.asPath.render = true ∧ r.communities.contains DOWN = false ∧
      r.nonRouting = false ∧ r.isBgpRoute = true

/-- The interface of a role. -/
def IfP (k : Nat) (r : Route) : Prop := Exportable r ∧ RoleP k r

/-- The interface of router `i`. -/
def P (i : Nat) (r : Route) : Prop := IfP (roleOf i) r

def cfgOf (u : Nat) : Configuration := (network.routers[u]?.map (·.config)).getD default

/-- All BGP links, labeled by the roles of sender and receiver; those from `edge0_0` also for
main-RIB routes. -/
def allLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  (List.range network.size).flatMap fun v =>
    ((network.routers[v]?.map (·.bgpLinks)).getD #[]).toList.flatMap fun l =>
      let s : LinkSpec (Nat × Nat × Bool) :=
        { sender := l.sender, receiver := v, session := l.session, label := (roleOf l.sender, roleOf v, false) }
      if roleOf l.sender == 0 then [s, { s with main := true, label := (0, roleOf v, true) }] else [s]

/-- The table of what every link keeps within the receiver's interface. -/
def keepTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg := cfgOf
  links := allLinks
  Pre lbl r := if lbl.2.2 then IfP lbl.1 r else IfP lbl.1 r ∧ r.bgp.isSome = true
  Post lbl _ o := ∀ z, o = some z → IfP lbl.2.1 z
  Err _ _ := True

/-- The CB-edges go up from `edge0_0` to the aggregation routers of pod 0 and on to the cores,
then down. -/
def cbLabel (lbl : Nat × Nat × Bool) : Bool :=
  lbl == (0, 2, false) || lbl == (2, 4, false) || lbl == (4, 3, false) || lbl == (3, 1, false) ||
    lbl == (2, 1, false)

def deliverLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  allLinks.filter fun l => !l.main && cbLabel l.label

/-- A route of the interface of role `k`, heard from `ip`. -/
def Delivered (k : Nat) (ip : Ip) : Option Route → Prop
  | some z => IfP k z ∧ z.nextHop = .ip ip
  | none => False

/-- The table of what the links of the CB-edges deliver. -/
def deliverTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg := cfgOf
  links := deliverLinks
  Pre lbl r := IfP lbl.1 r ∧ r.bgp.isSome = true
  Post lbl ip o := Delivered lbl.2.1 ip o
  Err _ _ := False

end FatTree.Open.K20.Sol
