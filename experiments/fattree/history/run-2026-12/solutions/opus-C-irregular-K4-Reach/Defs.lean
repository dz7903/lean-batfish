import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Interfaces and link tables for `FatTree.Irregular.K4.reach`

The routes each router may hold for the destination `10.0.0.0/24`, as predicates on their
attributes, by the role of the router:

* `e00` (`edge0_0`, router 12): its connected route, or the BGP route it originates (non-routing,
  empty AS path, not tagged down);
* `a0` (`aggr0_0`, `aggr0_1`): learned from `edge0_0`, path `4200000200`, not tagged down;
* `core`: learned from a pod-0 aggregation router, not tagged down;
* `ap` (aggregation routers of pods 1–3): learned from a core, tagged down;
* `edge` (other edge routers): anything.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

inductive Role | e00 | edge | a0 | ap | core | conn
  deriving DecidableEq, Repr, Inhabited, Lean.ToExpr

/-- The role of router `i` (indices of `network`, checked against the hostnames). -/
def roleOf (i : Nat) : Role :=
  if i = 12 then .e00
  else if i ≥ 13 then .edge
  else if i ≤ 1 then .a0
  else if i ≤ 7 then .ap
  else .core

/-- The community `65000:1`, which marks a route that went down a link. -/
def down : Community := .standard 4259840001

/-- The AS paths of each role, by their rendering. -/
def reA0 : Regex := re% "^4200000200$"
def reCore : Regex := re% "^(4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"
def reAP : Regex := re% "^420010000[0-3] (4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"

/-- A BGP route (not generated), without the communities that stop its export, whose
attributes satisfy `Φ`. -/
def BgpWith (Φ : BgpAttrs → Prop) (r : Route) : Prop :=
  r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false ∧ Φ a

/-- The non-BGP routes `edge0_0` may hold: its connected route. -/
def ConnOf (r : Route) : Prop :=
  r.bgp = none ∧ r.generated = false ∧ r.protocol = .connected

/-- The BGP routes of each role (`conn`: the main-RIB routes `edge0_0` sends). -/
def BgpOf : Role → Route → Prop
  | .conn => ConnOf
  | .e00 => fun r => r.nonRouting = true ∧
      BgpWith (fun a => a.asPath.render = "" ∧ a.communities.contains down = false) r
  | .edge => BgpWith fun _ => True
  | .a0 => BgpWith fun a => reA0.find a.asPath.render = true ∧ a.communities.contains down = false
  | .core => BgpWith fun a =>
      reCore.find a.asPath.render = true ∧
      a.communities.contains down = false
  | .ap => BgpWith fun a =>
      reAP.find a.asPath.render = true ∧
      a.communities.contains down = true

/-- The interface of each role. -/
def IfOf : Role → Route → Prop
  | .e00 => fun r => ConnOf r ∨ BgpOf .e00 r
  | ρ => BgpOf ρ

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := IfOf (roleOf i)

/-- The links of the network: each BGP session, seen from the receiver. -/
def allLinks : List (Nat × BgpLink) :=
  (List.range network.size).flatMap fun i =>
    ((network.routers[i]?).map (·.bgpLinks.toList)).getD [] |>.map fun l => (i, l)

/-- **Keeping the interfaces**: what a link delivers fits the receiver's BGP routes. Links into
the edge routers other than `edge0_0` are left out: their interface is everything. The links
out of `edge0_0` also carry main-RIB routes (`transferMain`). -/
def keepTable : Staged.LinkTable (Role × Role) where
  net := some FatTree.dst
  cfg := Staged.configAt snapshot
  links := allLinks.flatMap fun (i, l) =>
    let spec : Staged.LinkSpec (Role × Role) :=
      { sender := l.sender, receiver := i, session := l.session, label := (roleOf l.sender, roleOf i) }
    if l.sender = 12 then [spec, { spec with main := true, label := (.conn, roleOf i) }] else [spec]
  Pre lab r := BgpOf lab.1 r
  Post lab _ o := ∀ z, o = some z → BgpOf lab.2 z
  Err _ _ := True

/-- The CB-edges of the proof: from `edge0_0` up to the cores and down to every router. -/
def cbLinks : List (Nat × Nat) :=
  [(12, 0), (12, 1), (0, 8), (0, 9), (1, 10), (1, 11), (8, 2), (8, 4), (8, 6),
   (10, 3), (10, 5), (10, 7), (0, 13), (2, 14), (2, 15), (4, 16), (4, 17), (6, 18), (6, 19)]

/-- **Delivering**: over the links of the CB-edges, a BGP route of the sender gives a route,
whose next hop is the sender's address. -/
def deliverTable : Staged.LinkTable (Role × Role) where
  net := some FatTree.dst
  cfg := Staged.configAt snapshot
  links := (allLinks.filter fun (i, l) => cbLinks.contains (l.sender, i)).map fun (i, l) =>
    { sender := l.sender, receiver := i, session := l.session, label := (roleOf l.sender, roleOf i) }
  Pre lab r := BgpOf lab.1 r
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

end FatTree.Irregular.K4.Trial
