import experiments.fattree.runs.trial.Iface

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The BGP links of the network, labeled with the kinds of their sender and receiver; the links
of `edge0_0` also for the routes of its main RIB without BGP attributes, which it would export
directly (sender label 10). -/
def allLinks : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.flatMap fun v => v.bgpLinks.toList.flatMap fun l =>
    let s : LinkSpec (Nat × Nat) :=
      { sender := l.sender, receiver := v.index, session := l.session, label := (kind l.sender, kind v.index) }
    if kind l.sender = 0 then [s, { s with main := true, label := (10, kind v.index) }] else [s]

/-- What the invariant asks of a route the sender sends: of `edge0_0`, a BGP route with an
empty path (label 0) or a route without BGP attributes (label 10); of the others, their
interface. -/
def PreOf : Nat → Route → Prop
  | 0 => fun r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ NoStop a
  | 10 => fun r => r.generated = false ∧ r.bgp = none
  | k => Iface k

/-- What a receiver may get: nothing at `edge0_0`, which refuses the paths through its own AS;
at the others, a route of their interface heard from the sender. -/
def RecvOk : Nat → Ip → Route → Prop
  | 0 => fun _ _ => False
  | k => fun ip z => Iface k z ∧ (z.bgp.getD {}).receivedFrom = .ip ip

/-- The invariant: a route of the sender's interface reaches the receiver within its interface,
heard from the sender's address. -/
def invTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := configAt snapshot
  links := allLinks
  Pre k r := PreOf k.1 r
  Post k ip o := ∀ z, o = some z → RecvOk k.2 ip z
  Err _ _ := True

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt
theorem recvOk0 : RecvOk 0 = fun _ _ => False := rfl
theorem recvOk1 : RecvOk 1 = fun ip z => Iface 1 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := rfl
theorem recvOk2 : RecvOk 2 = fun ip z => Iface 2 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := rfl
theorem recvOk3 : RecvOk 3 = fun ip z => Iface 3 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := rfl
theorem recvOk4 : RecvOk 4 = fun ip z => Iface 4 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := rfl
theorem recvOk5 : RecvOk 5 = fun ip z => Iface 5 z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := rfl
theorem preOf0 : PreOf 0 = fun r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ NoStop a := rfl
theorem preOf10 : PreOf 10 = fun r => r.generated = false ∧ r.bgp = none := rfl
theorem preOf1 : PreOf 1 = Iface 1 := rfl
theorem preOf2 : PreOf 2 = Iface 2 := rfl
theorem preOf3 : PreOf 3 = Iface 3 := rfl
theorem preOf4 : PreOf 4 = Iface 4 := rfl
theorem preOf5 : PreOf 5 = Iface 5 := rfl
end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The links toward `edge0_0`'s farther side: from a router at distance `d` to one at `d + 1`. -/
def downLinks : List (LinkSpec (Nat × Nat)) :=
  network.routers.toList.flatMap fun v => v.bgpLinks.toList.flatMap fun l =>
    if dist (kind v.index) = dist (kind l.sender) + 1 then
      let s : LinkSpec (Nat × Nat) := { sender := l.sender, receiver := v.index, session := l.session, label := (kind l.sender, kind v.index) }
      if kind l.sender = 0 then [s, { s with main := true, label := (10, kind v.index) }] else [s]
    else []

/-- A route at its shortest length. -/
def Short (d : Nat) (r : Route) : Prop := ∀ a, r.bgp = some a → a.asPath.length = d

/-- The shortest paths of a kind. -/
def shape : Nat → Regex
  | 0 => reA0
  | 1 => reA0
  | 2 => reC
  | 3 => reC
  | 4 => reAP
  | _ => reEP

/-- A shortest path of its kind (for `edge0_0`, unused). -/
def ShapeOk : Nat → Route → Prop
  | 0 => fun _ => True
  | k => fun r => ∀ a, r.bgp = some a → Regex.find (shape k) a.asPath.render = true

/-- What the sender holds when it has converged: a shortest route of its interface (for
`edge0_0`, a BGP route with an empty path). -/
def DelPre (k : Nat) (r : Route) : Prop := PreOf k r ∧ Short (dist k) r ∧ ShapeOk k r

/-- The receiver gets a shortest route, with the sender's address as next hop. -/
def DelPost (k : Nat) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = dst ∧
    ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip ∧ a.asPath.length = dist k

/-- Delivery: over a link down from `edge0_0`, a shortest route of the sender reaches the
receiver as a shortest route, without error. -/
def delTable : LinkTable (Nat × Nat) where
  net := some dst
  cfg := configAt snapshot
  links := downLinks
  Pre k r := DelPre k.1 r
  Post k ip o := DelPost k.2 ip o
  Err _ _ := False

theorem delPre_def (k : Nat) (r : Route) : DelPre k r = (PreOf k r ∧ Short (dist k) r ∧ ShapeOk k r) := rfl
theorem shapeOk0 : ShapeOk 0 = fun _ => True := rfl
theorem shapeOk1 : ShapeOk 1 = fun r => ∀ a, r.bgp = some a → Regex.find reA0 a.asPath.render = true := rfl
theorem shapeOk2 : ShapeOk 2 = fun r => ∀ a, r.bgp = some a → Regex.find reC a.asPath.render = true := rfl
theorem shapeOk3 : ShapeOk 3 = fun r => ∀ a, r.bgp = some a → Regex.find reC a.asPath.render = true := rfl
theorem shapeOk4 : ShapeOk 4 = fun r => ∀ a, r.bgp = some a → Regex.find reAP a.asPath.render = true := rfl
theorem shapeOk5 : ShapeOk 5 = fun r => ∀ a, r.bgp = some a → Regex.find reEP a.asPath.render = true := rfl
theorem shape0 : shape 0 = reA0 := rfl
theorem shape1 : shape 1 = reA0 := rfl
theorem shape2 : shape 2 = reC := rfl
theorem shape3 : shape 3 = reC := rfl
theorem shape4 : shape 4 = reAP := rfl
theorem shape5 : shape 5 = reEP := rfl
theorem delPost_def (k : Nat) (ip : Ip) (o : Option Route) :
    DelPost k ip o = ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ z.network = dst ∧
      ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip ∧ a.asPath.length = dist k := rfl
theorem dist10 : dist 10 = 4 := rfl
theorem shapeOk10 : ShapeOk 10 = fun r => ∀ a, r.bgp = some a → Regex.find reEP a.asPath.render = true := rfl
theorem short_def (d : Nat) (r : Route) : Short d r = ∀ a, r.bgp = some a → a.asPath.length = d := rfl
theorem dist0 : dist 0 = 0 := rfl
theorem dist1 : dist 1 = 1 := rfl
theorem dist2 : dist 2 = 2 := rfl
theorem dist3 : dist 3 = 2 := rfl
theorem dist4 : dist 4 = 3 := rfl
theorem dist5 : dist 5 = 4 := rfl
end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish
theorem len_single (a : Nat) : AsPath.length #[AsSet.single a] = 1 := rfl
theorem len_single' (a : Nat) : AsPath.length (#[AsSet.single a] ++ #[]) = 1 := rfl
end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish
theorem containsAs_nil (a : Nat) : Bgp.AsPath.containsAs #[] a = false := by
  simp [Bgp.AsPath.containsAs]
theorem render_nil' : AsPath.render #[] = "" := rfl
end FatTree.Plain.K40.Sol
