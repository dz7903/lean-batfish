import LeanBatfishLib
import Crush.Frontend.Tactic
import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.Reach

/-!
# Definitions for the proof of `FatTree.Plain.K4.reach`

Routers by index: `aggr<p>_<i>` is `2p+i`, `core<c>` is `8+c`, `edge<p>_<x>` is `12+2p+x`.
The destination is announced by `edge0_0` (12). `dist v` is the length of a shortest AS path of
a route for the destination at `v`, and `reOf v` matches the renderings of those shortest paths.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-! ## Shortest paths -/

def dist : Nat → Nat
  | 12 => 0
  | 0 => 1 | 1 => 1
  | 13 => 2 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2
  | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3
  | _ => 4

def reE00 : Regex := re% "^$"
def reA0 : Regex := re% "^4200000200$"
def reE01 : Regex := re% "^420000010[01] 4200000200$"
def reC01 : Regex := re% "^4200000100 4200000200$"
def reC23 : Regex := re% "^4200000101 4200000200$"
def reA0x : Regex := re% "^420010000[01] 4200000100 4200000200$"
def reA1x : Regex := re% "^420010000[23] 4200000101 4200000200$"
def reE1 : Regex := re% "^(420000110[0] 420010000[01] 4200000100|420000110[1] 420010000[23] 4200000101) 4200000200$"
def reE2 : Regex := re% "^(420000210[0] 420010000[01] 4200000100|420000210[1] 420010000[23] 4200000101) 4200000200$"
def reE3 : Regex := re% "^(420000310[0] 420010000[01] 4200000100|420000310[1] 420010000[23] 4200000101) 4200000200$"

def reOf : Nat → Regex
  | 12 => reE00
  | 0 => reA0 | 1 => reA0
  | 13 => reE01
  | 8 => reC01 | 9 => reC01 | 10 => reC23 | 11 => reC23
  | 2 => reA0x | 4 => reA0x | 6 => reA0x
  | 3 => reA1x | 5 => reA1x | 7 => reA1x
  | 14 => reE1 | 15 => reE1
  | 16 => reE2 | 17 => reE2
  | _ => reE3

/-! ## Interfaces -/

/-- `edge0_0`'s own BGP route for the destination. -/
def OwnBgp (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = true ∧
  ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ a.asPath.length = 0 ∧ a.receivedFrom = .self ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- What `edge0_0` holds for the destination: its connected route, its own BGP route. -/
def Origin (r : Route) : Prop :=
  (r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false) ∨ OwnBgp r

/-- The AS path has `edge0_0`'s AS, so `edge0_0` refuses the route. Not unfolded for the solver:
the link conditions use it through the lemmas below. -/
@[irreducible] def HasOrigin (p : AsPath) : Prop := Bgp.AsPath.containsAs p 4200000200 = true

theorem HasOrigin.containsAs {p : AsPath} (h : HasOrigin p) :
    Bgp.AsPath.containsAs p 4200000200 = true := by
  unfold HasOrigin at h; exact h

theorem HasOrigin.prepend {p : AsPath} {a : Nat} (h : HasOrigin p) :
    HasOrigin (#[AsSet.single a] ++ p) := by
  unfold HasOrigin at h ⊢
  rw [AsPath.containsAs_prepend, h, Bool.or_true]

theorem HasOrigin.origin {p : AsPath} : HasOrigin (#[AsSet.single 4200000200] ++ p) := by
  unfold HasOrigin
  rw [AsPath.containsAs_prepend]; simp

/-- A route learned over the fabric, with its AS path satisfying `P`. -/
def Learned (r : Route) (P : BgpAttrs → Prop) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ a.originMechanism = .learned ∧
    a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    HasOrigin a.asPath ∧ P a

/-- The AS path is a shortest one at router `v`. -/
def Short (v : Nat) (a : BgpAttrs) : Prop :=
  Regex.find (reOf v) a.asPath.render = true ∧ a.asPath.length = dist v

/-- The interface of router `v`: the routes for the destination it may hold. -/
def Intf (v : Nat) (r : Route) : Prop :=
  match v with
  | 12 => Origin r
  | _ => Learned r (fun a => Short v a ∨ a.asPath.length > dist v)

/-- The routes router `v` selects once converged. -/
def Sel (v : Nat) (r : Route) : Prop :=
  match v with
  | 12 => OwnBgp r
  | _ => Learned r (Short v)

/-- Router `v` is `edge0_0`. -/
def IsOrigin : Nat → Prop
  | 12 => True
  | _ => False

/-- The router a route was received from. -/
def From (ip : Ip) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ a.receivedFrom = .ip ip

/-! ## Links -/

/-- Labels: `(0, w, v)` keeps the interfaces over the link from `w` to `v`; `(1, w, v)` delivers a
shortest path. -/
abbrev Label := Nat × Nat × Nat

/-- What a link keeps: the receiver's interface, the address it heard the route from, and from
`edge0_0` a shortest path. -/
def keepPost (w v : Nat) (ip : Ip) (o : Option Route) : Prop :=
  ∀ z, o = some z → Intf v z ∧ From ip z ∧ (IsOrigin w → Sel v z)

/-- What a link along a shortest path delivers. -/
def deliverPost (v : Nat) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ Intf v z ∧ Sel v z ∧ z.nextHop = .ip ip ∧ From ip z

def linkPre : Label → Route → Prop
  | (0, w, _), r => Intf w r ∧ ∃ a, r.bgp = some a
  | (1, w, _), r => Intf w r ∧ Sel w r
  | (_, w, _), r => Intf w r ∧ r.bgp = none

def linkPost : Label → Ip → Option Route → Prop
  | (1, _, v), ip, o => deliverPost v ip o
  | (_, w, v), ip, o => keepPost w v ip o

def linkErr : Label → String → Prop
  | (1, _, _), _ => False
  | _, _ => True

/-- The links of the network with what is asked of them: every link keeps the interfaces
(label `(0, w, v)`, and `(2, w, v)` for the main-RIB routes `edge0_0` could export directly);
every link along a shortest path delivers a route (label `(1, w, v)`). -/
def table : LinkTable Label where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := (List.range 20).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v, session := l.session, label := (0, l.sender, v) }) ++
    ((network.routers[v]!.bgpLinks.toList.filter (·.sender == 12)).map fun l =>
      { sender := l.sender, receiver := v, session := l.session, main := true,
        label := (2, l.sender, v) }) ++
    ((network.routers[v]!.bgpLinks.toList.filter (fun l => dist v == dist l.sender + 1)).map
      fun l => { sender := l.sender, receiver := v, session := l.session, label := (1, l.sender, v) })
  Pre := linkPre
  Post := linkPost
  Err := linkErr

end FatTree.Plain.K4.Sol
