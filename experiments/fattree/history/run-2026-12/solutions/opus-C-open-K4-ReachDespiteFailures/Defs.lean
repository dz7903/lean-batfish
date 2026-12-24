import Crush.Frontend.Tactic
import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-!
# Interfaces of the proof: the routes each router may hold for the destination

Routers are numbered as the snapshot's configurations: `aggr<p>_<i>` is `2p + i`, `core<c>` is
`8 + c`, `edge<p>_<x>` is `12 + 2p + x`. Only `edge0_0` (12) originates the destination; every
other router can only hold it over one fixed shape of path, which the interfaces state on the
rendering of the AS path.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model

/-- The community `65000:1` (`DOWN`): the route has gone down a link. -/
def down : Community := .standard 4259840001

/-- The route carries neither `NO_ADVERTISE` nor `NO_EXPORT`. -/
def NoAdv (r : Route) : Prop :=
  r.communities.contains Bgp.noAdvertise = false ∧ r.communities.contains Bgp.noExport = false

/-- The route was originated by the router itself. -/
def RfSelf (r : Route) : Prop := r.bgp.map (·.receivedFrom) = some .self

/-- The BGP routes `edge0_0` may hold for the destination: its own. -/
def Pb12 (r : Route) : Prop :=
  r.asPath.render = "" ∧ r.communities.contains down = false ∧ r.generated = false ∧ NoAdv r ∧
    RfSelf r

/-- The routes router `v` may hold for the destination (in the block of `dst`). -/
def P : Nat → Route → Prop
  -- aggr0_0, aggr0_1: from edge0_0
  | 0, r | 1, r => r.asPath.render = "4200000200" ∧ r.communities.contains down = false ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  -- aggr<p>_0, p ≠ 0: from core0 or core1
  | 2, r | 4, r | 6, r =>
      (r.asPath.render = "4200100000 4200000100 4200000200" ∨
        r.asPath.render = "4200100001 4200000100 4200000200") ∧
      r.communities.contains down = true ∧ r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  -- aggr<p>_1, p ≠ 0: from core2 or core3
  | 3, r | 5, r | 7, r =>
      (r.asPath.render = "4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
        r.asPath.render = "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.communities.contains down = true ∧ r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  -- core0, core1: from aggr0_0
  | 8, r | 9, r => r.asPath.render = "4200000100 4200000200" ∧ r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  -- core2, core3: from aggr0_1, which prepends its AS three more times
  | 10, r | 11, r =>
      r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200" ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  -- edge0_0: its own route
  | 12, r => (r.bgp = none ∧ r.generated = false) ∨ Pb12 r
  -- edge0_1: from aggr0_0 or aggr0_1
  | 13, r =>
      (r.asPath.render = "4200000100 4200000200" ∨
        r.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  | 14, r | 15, r =>
      (r.asPath.render = "4200001100 4200100000 4200000100 4200000200" ∨
        r.asPath.render = "4200001100 4200100001 4200000100 4200000200" ∨
        r.asPath.render = "4200001101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
        r.asPath.render = "4200001101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  | 16, r | 17, r =>
      (r.asPath.render = "4200002100 4200100000 4200000100 4200000200" ∨
        r.asPath.render = "4200002100 4200100001 4200000100 4200000200" ∨
        r.asPath.render = "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
        r.asPath.render = "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  | 18, r | 19, r =>
      (r.asPath.render = "4200003100 4200100000 4200000100 4200000200" ∨
        r.asPath.render = "4200003100 4200100001 4200000100 4200000200" ∨
        r.asPath.render = "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200" ∨
        r.asPath.render = "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      r.nonRouting = false ∧ r.generated = false ∧ NoAdv r
  | _, _ => False

/-- The links of the network: each BGP session, seen from its receiver, labeled by its sender
and receiver. -/
def links : List (Staged.LinkSpec (Nat × Nat × Bool)) :=
  network.routers.toList.flatMap fun r =>
    r.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := r.index, session := l.session,
        label := (l.sender, r.index, false) }

/-- The routes a BGP RIB may receive: for `edge0_0`, BGP routes only. -/
def Pk (v : Nat) (r : Route) : Prop := if v = 12 then Pb12 r else P v r

/-- What a link keeps: a route of the sender's interface arrives within the receiver's. -/
def keepTable : Staged.LinkTable (Nat × Nat × Bool) where
  net := some dst
  cfg := Staged.configAt snapshot
  links := links ++ (links.filter (·.sender == 12)).map fun l =>
    { l with main := true, label := (l.sender, l.receiver, true) }
  Pre l r := if l.2.2 then r.bgp = none ∧ r.generated = false else r.bgp.isSome = true ∧ P l.1 r
  Post l _ o := ∀ z, o = some z → Pk l.2.1 z
  Err _ _ := True

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

theorem render_empty : AsPath.render #[] = "" := rfl
theorem contains_empty (c : Community) : CommunitySet.contains {} c = false := by
  simp [CommunitySet.contains]

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model

/-- The links of the CB-edges, as (sender, receiver): edge0_0 up to aggr0_0 and aggr0_1, down
to edge0_1, up to the cores, down to the other pods' aggregation routers and their edges. -/
def cbLinks : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 13), (1, 13), (0, 8), (0, 9), (1, 10), (1, 11),
   (8, 2), (8, 4), (8, 6), (9, 2), (9, 4), (9, 6), (10, 3), (10, 5), (10, 7), (11, 3), (11, 5), (11, 7),
   (2, 14), (2, 15), (3, 14), (3, 15), (4, 16), (4, 17), (5, 16), (5, 17),
   (6, 18), (6, 19), (7, 18), (7, 19)]

/-- What a CB-edge's link delivers: a route of the sender's interface arrives, without error,
as a route for the destination with the sender's address as next hop. -/
def delivTable : Staged.LinkTable (Nat × Nat × Bool) where
  net := some dst
  cfg := Staged.configAt snapshot
  links := links.filter fun l => cbLinks.contains (l.sender, l.receiver)
  Pre l r := r.bgp.isSome = true ∧ P l.1 r
  Post _ ip o := ∃ z, o = some z ∧ z.network = dst ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Open.K4.Proof
