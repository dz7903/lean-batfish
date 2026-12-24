import LeanBatfishLib
import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# Interfaces and link table for the 12-pod `irregular` fat tree

Roles of the routers for the destination `10.0.0.0/24` (originated by `edge0_0`):

* `E00`: `edge0_0`, the origin;
* `A0`: the aggregation routers of pod 0, which hear the destination from `edge0_0` only;
* `C`: the cores, which hear it from the aggregation routers of pod 0 only;
* `A`: the other aggregation routers, which hear it from cores, tagged `65000:1` (down);
* `E`: the other edge routers.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

inductive Role | E00 | E | A0 | A | C
  deriving DecidableEq, Repr, Lean.ToExpr

def roleOfHost (h : String) : Role :=
  if h == "edge0_0" then .E00
  else if h.startsWith "edge" then .E
  else if h.startsWith "aggr0_" then .A0
  else if h.startsWith "aggr" then .A
  else .C

/-- The role of router `i`. -/
def role (i : Nat) : Role := roleOfHost (network.routers[i]!.config.hostname)

/-- The community `65000:1`: the route went down a link. -/
def down : Community := .standard 4259840001

/-- The block: the destination only. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- AS paths of the cores: an aggregation router of pod 0, then `edge0_0`. -/
def reC : Regex :=
  re% "^(420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"
/-- AS paths of the other aggregation routers: a core, then as at the cores. -/
def reA : Regex :=
  re% "^42001000[0-3][0-9] (420000010[0-5]|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- The routes for the destination a router of each role may hold. -/
def Iface : Role → Route → Prop
  | .E00, r => r.asPath.render = "" ∧ r.communities.contains down = false ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.generated = false
  | .A0, r => r.asPath.render = "4200000200" ∧ r.communities.contains down = false ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.bgp.isSome = true ∧ r.generated = false
  | .C, r => Regex.find reC r.asPath.render = true ∧ r.communities.contains down = false ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.bgp.isSome = true ∧ r.generated = false
  | .A, r => Regex.find reA r.asPath.render = true ∧ r.communities.contains down = true ∧
      r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.bgp.isSome = true ∧ r.generated = false
  | .E, r => r.bgp.isSome = true ∧ r.generated = false


theorem containsAs_nil (a : Nat) : Bgp.AsPath.containsAs #[] a = false := by
  simp [Bgp.AsPath.containsAs]

/-- The links over which the CB-graph needs the destination delivered. -/
def delivers : Role → Role → Bool
  | .E00, .A0 => true
  | .A0, .C => true
  | .C, .A => true
  | .A, .E => true
  | .A0, .E => true
  | _, _ => false

structure Label where
  src : Role
  dst : Role
  main : Bool := false
  deriving DecidableEq, Repr, Lean.ToExpr

def Post (lab : Label) (ip : Ip) (o : Option Route) : Prop :=
  cond (delivers lab.src lab.dst)
    (∃ z, o = some z ∧ z.network = FatTree.dst ∧ z.nextHop = .ip ip ∧ Iface lab.dst z ∧
      z.bgp.isSome = true)
    (∀ z, o = some z → Iface lab.dst z ∧ z.bgp.isSome = true)

def Err (lab : Label) (_ : String) : Prop := cond (delivers lab.src lab.dst) False True

/-- The BGP links of the network, labeled by the roles of their ends; the links from
`edge0_0` also for the main-RIB routes it could export directly. -/
def linkSpecs : List (LinkSpec Label) :=
  network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    let lab : Label := ⟨role l.sender, role r.index, false⟩
    let s : LinkSpec Label := { sender := l.sender, receiver := r.index, session := l.session,
                                label := lab }
    if role l.sender == .E00 then [s, { s with main := true, label := { lab with main := true } }]
    else [s]

def table : LinkTable Label where
  net := none
  cfg := configAt snapshot
  links := linkSpecs
  Pre lab r := r.network = FatTree.dst ∧ Iface lab.src r ∧
    cond lab.main True (r.bgp.isSome = true ∧ r.generated = false)
  Post lab ip o := Post lab ip o
  Err lab e := Err lab e

end FatTree.Irregular.K12.Proof
