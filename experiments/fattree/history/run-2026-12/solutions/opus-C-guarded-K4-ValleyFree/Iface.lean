import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Interfaces of the fat tree (4 pods, `guarded`) for the destination 10.0.0.0/24

The routes each router may hold for the destination, as predicates on the AS path's rendering
and the community `65000:1` (DOWN).
-/

namespace FatTree.Guarded.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The community `65000:1`, which marks a route that went down a link. -/
def down : Community := .standard 4259840001

/-- The block: the destination prefix. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- Renderings. -/
def sE : String := "4200000200"
def sA0E : String := "4200000100 4200000200"
def sA1E : String := "4200000101 4200000101 4200000101 4200000101 4200000200"

/-- The interface of router `i`. -/
def P₀ : Nat → Route → Prop
  | 12, r => r.asPath.render = "" ∧ r.communities.contains down = false
  | 0, r | 1, r => r.asPath.render = "4200000200" ∧ r.communities.contains down = false
  | 8, r | 9, r => r.asPath.render = "4200000100 4200000200" ∧ r.communities.contains down = false
  | 10, r | 11, r => r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧
      r.communities.contains down = false
  | 13, r => (r.asPath.render = "4200000100 4200000200" ∨
      r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true
  | 2, r | 4, r | 6, r => (r.asPath.render = "4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200100001 4200000100 4200000200") ∧ r.communities.contains down = true
  | 3, r | 5, r | 7, r => (r.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true
  | 14, r | 15, r => (r.asPath.render = "4200001100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200001100 4200100001 4200000100 4200000200" ∨
      r.asPath.render = "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render = "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true
  | 16, r | 17, r => (r.asPath.render = "4200002100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200002100 4200100001 4200000100 4200000200" ∨
      r.asPath.render = "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render = "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true
  | 18, r | 19, r => (r.asPath.render = "4200003100 4200100000 4200000100 4200000200" ∨
      r.asPath.render = "4200003100 4200100001 4200000100 4200000200" ∨
      r.asPath.render = "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
      r.asPath.render = "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true
  | _, _ => False

/-- The interface of router `i`: `P₀`, and no community that stops a route from being sent. -/
def P (i : Nat) (r : Route) : Prop :=
  P₀ i r ∧ r.communities.contains Bgp.noAdvertise = false ∧
    r.communities.contains Bgp.noExport = false ∧ r.generated = false ∧
    (if i = 12 then ∀ a, r.bgp = some a → a.receivedFrom = .self else r.nonRouting = false)

/-- What a link's condition asks: that the transfer of a BGP route (`keep`) or the direct export
of a main-RIB route (`keepMain`) stays within the receiver's interface, or that a route gets
through (`deliver`). -/
inductive Kind | keep | keepMain | deliver
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Labels: kind, sender, receiver. -/
abbrev Label := Kind × Nat × Nat

/-- The links over which the CB-graph needs a route delivered (sender, receiver). -/
def deliverPairs : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 8), (0, 9), (0, 13), (1, 10), (1, 11),
   (8, 2), (8, 4), (8, 6), (10, 3), (10, 5), (10, 7),
   (2, 14), (2, 15), (4, 16), (4, 17), (6, 18), (6, 19)]

def keepSpec (v : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := v, session := l.session, label := (.keep, l.sender, v) }

def keepMainSpec (v : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := v, session := l.session, main := true,
    label := (.keepMain, l.sender, v) }

def deliverSpec (v : Nat) (l : BgpLink) : LinkSpec Label :=
  { sender := l.sender, receiver := v, session := l.session, label := (.deliver, l.sender, v) }

/-- What is asked of the link of `l` at router `v`. -/
def specsOf (v : Nat) (l : BgpLink) : List (LinkSpec Label) :=
  keepSpec v l :: (if l.sender = 12 then [keepMainSpec v l] else []) ++
    (if deliverPairs.contains (l.sender, v) then [deliverSpec v l] else [])

/-- The links of the network with what is asked of each. -/
def linkSpecs : List (LinkSpec Label) :=
  (List.range network.size).flatMap fun v =>
    network.routers[v]!.bgpLinks.toList.flatMap (specsOf v)

def Pre : Label → Route → Prop
  | (.keep, u, _), r => P u r ∧ r.bgp.isSome = true
  | (.keepMain, u, _), r => P u r ∧ r.bgp.isNone = true
  | (.deliver, u, _), r => P u r ∧ r.bgp.isSome = true

def Post : Label → Ip → Option Route → Prop
  | (.keep, _, v), _, o | (.keepMain, _, v), _, o => ∀ z, o = some z → P v z ∧ z.bgp.isSome = true
  | (.deliver, _, _), ip, o => o.isSome = true ∧ o.map (·.nextHop) = some (.ip ip)

def Err : Label → String → Prop
  | (.deliver, _, _), _ => False
  | _, _ => True

def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := linkSpecs
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Guarded.K4.VF
