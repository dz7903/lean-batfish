import LeanBatfishLib
import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Interfaces of the routers for the destination 10.0.0.0/24

The routes each router may hold for the destination, as predicates on their attributes: the
rendering of the AS path (one of a few literal strings), the community `65000:1` (`DOWN`),
and two flags.
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model

/-- The community `65000:1`. -/
def down : Community := .standard 4259840001

/-- `s` is one of the strings `ts`. -/
def RenderIn (s : String) : List String → Prop
  | [] => False
  | t :: ts => s = t ∨ RenderIn s ts

/-- The AS paths, as rendered, that router `u` may hold for the destination. -/
def strs : Nat → List String
  -- edge0_0: its own route
  | 12 => [""]
  -- aggregation routers of pod 0: from edge0_0
  | 0 | 1 => ["4200000200"]
  -- cores: from the aggregation routers of pod 0
  | 8 | 9 => ["4200000100 4200000200"]
  | 10 | 11 => ["4200000101 4200000101 4200000101 4200000101 4200000200"]
  -- edge0_1: from the aggregation routers of pod 0
  | 13 => ["4200000100 4200000200",
      "4200000101 4200000101 4200000101 4200000101 4200000200"]
  -- aggregation routers of pods 1-3: from a core
  | 2 | 4 | 6 => ["4200100000 4200000100 4200000200", "4200100001 4200000100 4200000200"]
  | 3 | 5 | 7 => ["4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  -- edge routers of pods 1-3
  | 14 | 15 => ["64600 4200100000 4200000100 4200000200",
      "64600 4200100001 4200000100 4200000200",
      "64601 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "64601 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 16 | 17 => ["4200002100 4200002100 4200100000 4200000100 4200000200",
      "4200002100 4200002100 4200100001 4200000100 4200000200",
      "4200002101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200002101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | 18 | 19 => ["4200003100 4200100000 4200000100 4200000200",
      "4200003100 4200100001 4200000100 4200000200",
      "4200003101 4200100002 4200000101 4200000101 4200000101 4200000101 4200000200",
      "4200003101 4200100003 4200000101 4200000101 4200000101 4200000101 4200000200"]
  | _ => []

/-- What else router `u` knows of the attributes: whether routes are tagged `DOWN`, and that
`edge0_0` holds only its own route. -/
def C : Nat → BgpAttrs → Prop
  | 12, a => a.communities.contains down = false ∧ a.receivedFrom = .self
  | 0, a | 1, a => a.communities.contains down = false
  | 2, a | 3, a | 4, a | 5, a | 6, a | 7, a => a.communities.contains down = true
  | _, _ => True

/-- The BGP attributes router `u` may hold for the destination (besides the well-known
communities). -/
def A0 (u : Nat) (a : BgpAttrs) : Prop := RenderIn a.asPath.render (strs u) ∧ C u a

/-- The BGP attributes router `u` may hold for the destination (besides the well-known communities). -/
def A (u : Nat) (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
    A0 u a

/-- The BGP attributes of a route for the destination at router `u`; only `edge0_0` may also
hold one without, its connected route. -/
def B : Nat → Route → Prop
  | 12, r => (r.bgp = none ∧ r.protocol = .connected) ∨ ∃ a, r.bgp = some a ∧ A 12 a
  | 0, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 0 a
  | 1, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 1 a
  | 2, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 2 a
  | 3, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 3 a
  | 4, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 4 a
  | 5, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 5 a
  | 6, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 6 a
  | 7, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 7 a
  | 8, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 8 a
  | 9, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 9 a
  | 10, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 10 a
  | 11, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 11 a
  | 13, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 13 a
  | 14, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 14 a
  | 15, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 15 a
  | 16, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 16 a
  | 17, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 17 a
  | 18, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 18 a
  | 19, r => r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ A 19 a
  | _, _ => False

/-- The interface of router `u` for the destination: a routing route that is not generated,
with BGP attributes of `A u`, or, at `edge0_0`, without BGP attributes (its connected route). -/
def P (u : Nat) (r : Route) : Prop :=
  r.generated = false ∧ B u r

end FatTree.Irregular.K4.VF
