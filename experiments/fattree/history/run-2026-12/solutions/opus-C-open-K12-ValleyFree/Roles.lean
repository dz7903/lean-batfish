import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Roles of the routers and their interfaces for the destination

The routes a router may hold for the destination (`dst`, the server subnet of `edge0_0`) are
given by an *interface* (`Iface`): a kind and a finite set of AS-path renderings.

| Router | Paths (rendered) | DOWN (65000:1) |
| --- | --- | --- |
| `edge0_0` | `""` (its own route, or the connected one) | no |
| `aggr0_i` | `4200000200` | no |
| `core c` | `s6 (c/6)`: through `aggr0_(c/6)` (`aggr0_1` prepends 3 times) | no |
| `edge0_x`, `x ≠ 0` | one of the six `s6 i` | yes |
| `aggr p_j`, `p ≠ 0` | a core, then its `s6` (`SA`, 36 paths) | yes |
| `edge p_x`, `p ≠ 0` | an aggregation router of pod `p`, then a path of `SA` (`SE p`) | yes |

No route of another kind for the destination ever enters the fabric: cores refuse it from the
WAN (`FROM-WAN` denies 10.0.0.0/8), aggregation routers of pod 0 refuse paths through their pod
from the cores, routes that went down are never sent up, and edge routers send only their own
prefixes.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-! ## Hosts -/

/-- A hostname as its kind (`edge`, `aggr`, `core`) and its two numbers (pod and index, or the
core's number and 0). -/
def parseHost (h : String) : Option (String × Nat × Nat) :=
  let cs := h.toList
  let kind := String.ofList (cs.take 4)
  let rest := String.ofList (cs.drop 4)
  if kind == "core" then (rest.toNat?).map fun c => ("core", c, 0)
  else match rest.splitOn "_" with
    | [a, b] => do
      let p ← a.toNat?
      let x ← b.toNat?
      pure (kind, p, x)
    | _ => none

/-- The host of router `v`, parsed. -/
def hostAt (v : Nat) : Option (String × Nat × Nat) :=
  parseHost (network.routers[v]?.map (·.config.hostname) |>.getD "")

/-! ## AS numbers and paths -/

def aggrAs (p i : Nat) : Nat := 4200000000 + 1000 * p + 100 + i
def edgeAs (p x : Nat) : Nat := 4200000000 + 1000 * p + 200 + x
def coreAs (c : Nat) : Nat := 4200100000 + c

/-- The path of a core of group `i` (linked to `aggr0_i`), rendered: `aggr0_1` prepends its AS
three times. -/
def s6 (i : Nat) : String :=
  if i = 1 then "4200000101 4200000101 4200000101 4200000101 4200000200"
  else toString (aggrAs 0 i) ++ " 4200000200"

/-- The paths of the routers `edge0_x`, `x ≠ 0`. -/
def S6 : List String := (List.range 6).map s6

/-- The paths of the aggregation routers `aggr p_j` of the other pods: through a core of group
`j`. -/
def SA (j : Nat) : List String :=
  (List.range 6).map fun k => toString (coreAs (6 * j + k)) ++ " " ++ s6 j

/-- The paths an edge router of pod `p ≠ 0` learns from `aggr p_j`. -/
def SEj (p j : Nat) : List String := (SA j).map fun t => toString (aggrAs p j) ++ " " ++ t

/-- The paths of the edge routers of pod `p ≠ 0`. -/
def SE (p : Nat) : List String := (List.range 6).flatMap (SEj p)

/-! ## Interfaces -/

/-- An interface: its kind and its paths. Kinds: 0, any route; 1, the routes of `edge0_0`
(not necessarily BGP routes); 2, BGP routes without the community DOWN; 3, BGP routes with
it; 5, the BGP routes of `edge0_0`. -/
abbrev Iface := Nat × List String

/-- The community DOWN, 65000:1, which routes get when they go down a link. -/
def down : Community := .standard 4259840001

/-- The routes of an interface. -/
def IfaceSem : Iface → Route → Prop
  | (0, _), _ => True
  | (1, _), r => r.generated = false ∧ r.asPath.render = "" ∧
      r.communities.contains down = false ∧ r.communities.contains Bgp.noExport = false ∧
      r.communities.contains Bgp.noAdvertise = false
  | (2, S), r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render ∈ S ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains Bgp.noAdvertise = false
  | (3, S), r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render ∈ S ∧
      a.communities.contains down = true ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains Bgp.noAdvertise = false
  | (6, _), r => ∃ a, r.bgp = some a
  | (5, _), r => r.generated = false ∧ ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains Bgp.noAdvertise = false
  | _, _ => False

/-- The interface of router `v`. -/
def ifaceOf (v : Nat) : Iface :=
  match hostAt v with
  | some ("edge", 0, 0) => (1, [])
  | some ("aggr", 0, _) => (2, ["4200000200"])
  | some ("core", c, _) => (2, [s6 (c / 6)])
  | some ("edge", 0, _) => (3, S6)
  | some ("aggr", _, j) => (3, SA j)
  | some ("edge", p, _) => (3, SE p)
  | _ => (4, [])

/-- The interface a link from `u` is checked from: any route from an edge router other than
`edge0_0` (they send only their own prefixes). -/
def preOf (u : Nat) : Iface :=
  match hostAt u with
  | some ("edge", 0, 0) => ifaceOf u
  | some ("edge", _, _) => (0, [])
  | _ => ifaceOf u

/-- The interface of router `v`, as a predicate on its routes. -/
def P (v : Nat) (r : Route) : Prop := IfaceSem (ifaceOf v) r

/-- Whether the destination is carried over the link from `u` to `v` along the CB-graph. -/
def carries (u v : Nat) : Bool :=
  match hostAt u, hostAt v with
  | some ("edge", 0, 0), some ("aggr", 0, _) => true
  | some ("aggr", 0, _), some ("core", _, _) => true
  | some ("aggr", 0, _), some ("edge", 0, x) => x != 0
  | some ("core", _, _), some ("aggr", p, _) => p != 0
  | some ("aggr", p, _), some ("edge", q, _) => p != 0 && p == q
  | _, _ => false

/-- What a link from `u` to `v` is checked to deliver into `v`'s interface: from `aggr0_i` to
`edge0_x`, the path through `aggr0_i`; from `aggr p_j` to an edge router of pod `p`, the paths
through `aggr p_j`; into `edge0_0`, only its BGP routes. -/
def postOf (u v : Nat) : Iface :=
  match hostAt u, hostAt v with
  | _, some ("edge", 0, 0) => (5, [])
  | some ("aggr", 0, i), some ("edge", 0, _) => (3, [s6 i])
  | some ("aggr", p, j), some ("edge", _, _) => (3, SEj p j)
  | _, _ => ifaceOf v

/-- An interface within another. -/
def ifaceSub (i j : Iface) : Bool :=
  (i.1 == j.1 && i.2.all (· ∈ j.2)) || (i.1 == 5 && j.1 == 1)

theorem ifaceSem_mono {i j : Iface} (h : ifaceSub i j = true) {r : Route} (hr : IfaceSem i r) :
    IfaceSem j r := by
  obtain ⟨k, S⟩ := i
  obtain ⟨k', S'⟩ := j
  simp only [ifaceSub, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨rfl, hS⟩ | ⟨rfl, rfl⟩
  · match k, hr with
    | 0, _ => trivial
    | 1, hr => exact hr
    | 2, ⟨hg, a, ha, hp, h1⟩ => exact ⟨hg, a, ha, hS _ hp, h1⟩
    | 3, ⟨hg, a, ha, hp, h1⟩ => exact ⟨hg, a, ha, hS _ hp, h1⟩
    | 5, hr => exact hr
    | 6, hr => exact hr
    | k + 7, hr => exact hr.elim
    | 4, hr => exact hr.elim
  · obtain ⟨hg, a, ha, hp, h1, h2, h3⟩ := hr
    refine ⟨hg, ?_, ?_, ?_, ?_⟩ <;> simp [Route.asPath, Route.communities, ha, hp, h1, h2, h3]

end FatTree.Open.K12.Trial
