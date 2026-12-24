import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Definitions of the proof: interfaces, the link table
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The community `65000:1`, set on routes that went down a link. -/
def DOWN : Community := .standard 4259840001

/-- The block: the destination prefix. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- Roles of the routers for the destination. -/
inductive Role | e0 | a0 | core | a | e
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def roleOf (i : Nat) : Role :=
  if i < 2 then .a0 else if i < 8 then .a else if i < 12 then .core else if i = 12 then .e0
  else .e

/-- AS paths at the aggregation routers of pod 0. -/
def reA0 : Regex := re% "^4200000200$"
/-- AS paths at the cores. -/
def reCore : Regex := re% "^(4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- AS paths at the aggregation routers of the other pods. -/
def reA : Regex :=
  re% "^420010000[0-3] (4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The interfaces: the routes for the destination each role may hold. -/
def Iface : Role → Route → Prop
  | .e0, r => r.generated = false ∧
      ∀ a, r.bgp = some a → a.asPath.render = "" ∧
        a.communities.contains DOWN = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ a.receivedFrom = .self
  | .a0, r => r.generated = false ∧ r.nonRouting = false ∧
      ∃ a, r.bgp = some a ∧ a.asPath.render = "4200000200" ∧
        a.communities.contains DOWN = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false
  | .core, r => r.generated = false ∧ r.nonRouting = false ∧
      ∃ a, r.bgp = some a ∧ reCore.find a.asPath.render = true ∧
        a.communities.contains DOWN = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false
  | .a, r => r.generated = false ∧ r.nonRouting = false ∧
      ∃ a, r.bgp = some a ∧ reA.find a.asPath.render = true ∧
        a.communities.contains DOWN = true ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false
  | .e, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a

/-- The links over which a route for the destination goes on. -/
def deliverable : Role → Role → Bool
  | .e0, .a0 | .a0, .e | .a0, .core | .core, .a | .a, .e => true
  | _, _ => false

/-- What is asked of a link: that it keeps BGP routes (`keep`) or main-RIB routes exported
directly (`keepMain`) within the receiver's interface, or that it delivers a route. -/
inductive Lbl
  | keep (s t : Role)
  | keepMain (s t : Role)
  | deliver (s t : Role)
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

def Pre : Lbl → Route → Prop
  | .keep s _, r => Iface s r ∧ r.bgp.isSome = true
  | .keepMain s _, r => Iface s r ∧ r.bgp = none
  | .deliver s _, r => Iface s r ∧ r.bgp.isSome = true

def Post : Lbl → Ip → Option Route → Prop
  | .keep _ t, _, o => ∀ z, o = some z → Iface t z ∧ z.bgp.isSome = true
  | .keepMain _ t, _, o => ∀ z, o = some z → Iface t z ∧ z.bgp.isSome = true
  | .deliver _ _, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = FatTree.dst

def Err : Lbl → String → Prop
  | .keep _ _, _ => True
  | .keepMain _ _, _ => True
  | .deliver _ _, _ => False

def cfgOf (u : Nat) : Configuration := (network.routers[u]!).config

def specs : List (LinkSpec Lbl) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let s := roleOf l.sender
    let t := roleOf r.index
    [{ sender := l.sender, receiver := r.index, session := l.session, label := .keep s t },
     { sender := l.sender, receiver := r.index, session := l.session, main := true,
       label := .keepMain s t }] ++
    (if deliverable s t then
      [{ sender := l.sender, receiver := r.index, session := l.session, label := .deliver s t }]
     else [])

def table : LinkTable Lbl where
  net := some FatTree.dst
  cfg := cfgOf
  links := specs
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Guarded.K4.Proof
