import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Interfaces: the routes each router may hold for the destination

Predicates on a route's attributes (AS-path rendering, communities, a few flags), one per
role of router.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model

/-- The roles of the routers, for the routes to `10.0.0.0/24`: `edge0_0` (`e00`), the
aggregation routers of pod 0 (`a0`), cores 0 and 1 (`c0`) and 2 and 3 (`c1`), the first and
second aggregation routers of the other pods (`g0`, `g1`), `edge0_1` (`e01`) and the other edge
routers (`ed`). -/
inductive Role | e00 | a0 | c0 | c1 | g0 | g1 | e01 | ed
  deriving DecidableEq, Repr, Lean.ToExpr, Inhabited

/-- The role of the router of index `i`. -/
def role (i : Nat) : Role :=
  if i < 2 then .a0
  else if i < 8 then (if i % 2 = 0 then .g0 else .g1)
  else if i < 10 then .c0
  else if i < 12 then .c1
  else if i = 12 then .e00
  else if i = 13 then .e01
  else .ed

/-- The community `65000:1` that marks routes that went down a link. -/
def down : Community := .standard 4259840001

/-- The interface of each role: what a route for the destination at such a router satisfies. -/
def P : Role → Route → Prop
  | .e00, r => match r.bgp with
    | none => r.generated = false ∧ r.protocol = .connected
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = true ∧ a.asPath.render = "" ∧
        a.communities.contains down = false ∧ a.receivedFrom = .self
  | .a0, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ a.asPath.render = "4200000200" ∧
        a.communities.contains down = false
  | .c0, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧
        a.asPath.render = "4200000100 4200000200" ∧
        a.communities.contains down = false
  | .c1, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧
        a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧
        a.communities.contains down = false
  | .g0, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ a.communities.contains down = true ∧
        (a.asPath.render = "4200100000 4200000100 4200000200" ∨
         a.asPath.render = "4200100001 4200000100 4200000200")
  | .g1, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ a.communities.contains down = true ∧
        (a.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200")
  | .e01, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧
        (a.asPath.render = "4200000100 4200000200" ∨
         a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200")
  | .ed, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧
        (a.asPath.render = "4200001100 4200100000 4200000100 4200000200" ∨
         a.asPath.render = "4200001100 4200100001 4200000100 4200000200" ∨
         a.asPath.render = "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200002100 4200100000 4200000100 4200000200" ∨
         a.asPath.render = "4200002100 4200100001 4200000100 4200000200" ∨
         a.asPath.render = "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200003100 4200100000 4200000100 4200000200" ∨
         a.asPath.render = "4200003100 4200100001 4200000100 4200000200" ∨
         a.asPath.render = "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
         a.asPath.render = "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200")

/-- The interface of the sender of a link, split for `edge0_0` between its BGP routes, which
the link carries, and the other routes of its main RIB (`main`). -/
def Pk : Role → Bool → Route → Prop
  | .e00, false, r => match r.bgp with
    | none => False
    | some a => r.generated = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
        a.communities.contains Bgp.noExport = false ∧ r.nonRouting = true ∧ a.asPath.render = "" ∧
        a.communities.contains down = false ∧ a.receivedFrom = .self
  | .e00, true, r => match r.bgp with
    | none => r.generated = false ∧ r.protocol = .connected
    | some _ => False
  | s, _, r => P s r

/-- The interface of router `i`. -/
def Pi (i : Nat) : Route → Prop := P (role i)

/-- The links of the network, each labeled with the roles of its sender and receiver, and the
links from `edge0_0` once more for the routes of its main RIB that are not BGP routes. -/
def linkSpecs : List (Staged.LinkSpec (Role × Role × Bool)) :=
  (List.range network.size).flatMap fun i =>
    (network.routers[i]!.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := i, session := l.session, label := (role l.sender, role i, false) }) ++
    (network.routers[i]!.bgpLinks.toList.filterMap fun l =>
      if l.sender = 12 then
        some { sender := l.sender, receiver := i, session := l.session, main := true,
               label := (role l.sender, role i, true) }
      else none)

/-- The links keep routes within the interfaces. -/
def keepTable : Staged.LinkTable (Role × Role × Bool) where
  net := some FatTree.dst
  cfg := Staged.configAt snapshot
  links := linkSpecs
  Pre l r := Pk l.1 l.2.2 r
  Post l _ o := ∀ z, o = some z → Pk l.2.1 false z
  Err _ _ := True

/-- The links of the CB-edges, from sender to receiver: up from `edge0_0` to the cores through
the aggregation routers of pod 0, and down from them. -/
def cbLinks : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 8), (0, 9), (1, 10), (1, 11), (0, 13), (1, 13)] ++
  ([2, 4, 6].flatMap fun a => [(8, a), (9, a)]) ++
  ([3, 5, 7].flatMap fun a => [(10, a), (11, a)]) ++
  ([1, 2, 3].flatMap fun p => [(2 * p, 12 + 2 * p), (2 * p, 13 + 2 * p),
    (2 * p + 1, 12 + 2 * p), (2 * p + 1, 13 + 2 * p)])

/-- The session of router `v` with router `u`. -/
def linkOf (u v : Nat) : Option BgpLink := network.routers[v]!.bgpLinks.find? (·.sender = u)

/-- The links of the CB-edges, with their sessions. -/
def deliverSpecs : List (Staged.LinkSpec (Role × Role)) :=
  cbLinks.filterMap fun (u, v) => (linkOf u v).map fun l =>
    { sender := u, receiver := v, session := l.session, label := (role u, role v) }

/-- The links of the CB-edges deliver a route within the receiver's interface, with the
sender's address as next hop. -/
def deliverTable : Staged.LinkTable (Role × Role) where
  net := some FatTree.dst
  cfg := Staged.configAt snapshot
  links := deliverSpecs
  Pre l r := Pk l.1 false r
  Post l ip o := ∃ z, o = some z ∧ Pk l.2 false z ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Guarded.K4.Proof
