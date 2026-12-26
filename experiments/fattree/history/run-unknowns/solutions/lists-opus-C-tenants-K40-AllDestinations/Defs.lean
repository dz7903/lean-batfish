import LeanBatfishLib
import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.Regexes

/-!
# Interfaces and labels, independent of the fat tree's size

The routes a router may hold for the server subnet of an edge router `E` are given by the
router's *role* with respect to `E` (`E` itself, another edge router, an aggregation router, a
core), by AS-path facts relative to the router that holds them, and by the tenants of `E`: a
route for `E`'s subnet carries none of the tenant communities `65100:t` that `E` does not tag
with. The links' verification conditions are triples about `transfer`, one per label, proved by
`link_classes`.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- `65000:1`, the community of routes that went down a link. -/
def DOWN : Community := .standard 4259840001

/-- `65100:t`, the community of tenant `t` (the tenants that links are closed to are 1 to 4). -/
def ten : Nat → Community
  | 1 => .standard 4266393601
  | 2 => .standard 4266393602
  | 3 => .standard 4266393603
  | 4 => .standard 4266393604
  | 5 => .standard 4266393605
  | 6 => .standard 4266393606
  | 7 => .standard 4266393607
  | 8 => .standard 4266393608
  | _ => .standard 4266393600

/-- The route carries community `c`. -/
def has (r : Route) (c : Community) : Bool := (r.bgp.getD {}).communities.contains c

/-- The route carries none of the tenants of `m`. -/
def NoneOf : List Nat → Route → Prop
  | [], _ => True
  | t :: ts, r => has r (ten t) = false ∧ NoneOf ts r

/-- The route's AS path renders to a string `re` matches. -/
def PathIn (re : Regex) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ re.find a.asPath.render = true

/-- The route's AS path renders to a string one of `f p`, `p ∈ ps`, matches. -/
def PathAny (f : Nat → Regex) : List Nat → Route → Prop
  | [], _ => False
  | p :: ps, r => PathIn (f p) r ∨ PathAny f ps r

/-! ## Lists of pods and indices, written out -/

/-- The pods other than `p`. -/
def podsExcept : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 1 => [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 2 => [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 3 => [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 4 => [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 5 => [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 6 => [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 7 => [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 8 => [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 9 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 10 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 11 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 12 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 13 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 14 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 15 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 16 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 17 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 18 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 19 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 20 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 21 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 22 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 23 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 24 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 25 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 26 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 27 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 28 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 29 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 30 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39]
  | 31 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39]
  | 32 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39]
  | 33 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39]
  | 34 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39]
  | 35 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39]
  | 36 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39]
  | 37 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39]
  | 38 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39]
  | 39 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]
  | _ => []

/-- The indices other than `x`. -/
def idxExcept : Nat → List Nat
  | 0 => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 1 => [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 2 => [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 3 => [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 4 => [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 5 => [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 6 => [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 7 => [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 8 => [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 9 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 10 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19]
  | 11 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19]
  | 12 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19]
  | 13 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19]
  | 14 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19]
  | 15 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]
  | 16 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19]
  | 17 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19]
  | 18 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19]
  | 19 => [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  | _ => []

/-- All pods. -/
def allPods : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39]

/-! ## Roles -/

/-- No well-known community that stops a route. -/
def Plain (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The route `E` originates: weight 32768, not down, empty AS path. -/
def OrigE (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.weight = 32768 ∧ a.communities.contains DOWN = false ∧
    a.receivedFrom = .self ∧ a.asPath.render = "" ∧ Plain a

/-- Routes received from above by an edge router: down, weight 0. -/
def RoleXE (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.communities.contains DOWN = true ∧
    a.originMechanism = .learned ∧ a.receivedFrom ≠ .self

/-- At the edge router `E` whose subnet the route is for: its connected route, the route it
originates, or routes it received from above. -/
def RoleOE (r : Route) : Prop :=
  r.generated = false ∧ (r.bgp = none ∨ OrigE r ∨ RoleXE r)

/-- At an aggregation router: received routes; those from below are preferred to those that
went down. -/
def RoleA (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧
  ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.originMechanism = .learned ∧ Plain a ∧
    ((a.communities.contains DOWN = false ∧ 150 ≤ a.localPreference) ∨
     (a.communities.contains DOWN = true ∧ a.localPreference ≤ 120))

/-- At a core: received routes. -/
def RoleC (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Plain a

/-- The route was received from address `ip`. -/
def FromIp (r : Route) (ip : Ip) : Prop := ∃ a, r.bgp = some a ∧ a.receivedFrom = .ip ip

/-! ## Labels of links -/

/-- What is asked of a link. `t` is a tenant, `m` the tenants the link is closed to, `p` a pod,
`i` and `x` indices. -/
inductive Lbl where
  /-- Any link: a route without tenant `t` gets none (unless the sender tags with `t`). -/
  | tn (t : Nat)
  /-- The same for the main-RIB routes an edge router exports directly. -/
  | tnM (t : Nat)
  /-- From an edge router of pod `p` up, for its own subnet. -/
  | oeA (p : Nat)
  /-- The same, its connected route exported directly. -/
  | oeM (p : Nat)
  /-- From an edge router up, for another subnet: nothing. -/
  | xeA
  /-- From an aggregation router down to an edge router. -/
  | aE
  /-- From an aggregation router of pod `p` and index `i` up to a core. -/
  | aC (p i : Nat)
  /-- From an aggregation router up, routes that went down: nothing. -/
  | xaC
  /-- From a core down to the aggregation router of pod `p` and index `i`. -/
  | cA (p i : Nat)
  /-- Deliveries, over links open to the route. -/
  | dOeA (m : List Nat) (x : Nat)
  | dAEn (m : List Nat) (x : Nat)
  | dAEf (m : List Nat) (p : Nat)
  | dAC (m : List Nat) (p : Nat)
  | dCA (m : List Nat) (p : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

def Pre : Lbl → Route → Prop
  | .tn t, r => r.bgp.isSome = true ∧ has r (ten t) = false
  | .tnM t, r => r.bgp = none ∧ r.generated = false ∧ has r (ten t) = false
  | .oeA _, r => RoleOE r ∧ r.bgp.isSome = true
  | .oeM _, r => r.generated = false ∧ r.bgp = none
  | .xeA, r => RoleXE r
  | .aE, r => RoleA r
  | .aC p _, r => RoleA r ∧ (has r DOWN = false → PathIn (reEdgePod p) r)
  | .xaC, r => RoleA r ∧ has r DOWN = true
  | .cA _ i, r => RoleC r ∧ PathAny reAEPod allPods r ∧ PathIn (reIdx i) r
  | .dOeA m _, r => OrigE r ∧ NoneOf m r
  | .dAEn m x, r => RoleA r ∧ has r DOWN = false ∧ PathAny reEdgeIdx (idxExcept x) r ∧ NoneOf m r
  | .dAEf m p, r => RoleA r ∧ PathAny reCAEPod (podsExcept p) r ∧ NoneOf m r
  | .dAC m p, r => RoleA r ∧ has r DOWN = false ∧ PathIn (reEdgePod p) r ∧ NoneOf m r
  | .dCA m p, r => RoleC r ∧ PathAny reAEPod (podsExcept p) r ∧ NoneOf m r

def Post : Lbl → Ip → Option Route → Prop
  | .tn t, _, o | .tnM t, _, o => ∀ z, o = some z → has z (ten t) = false
  | .oeA p, ip, o | .oeM p, ip, o => ∀ z, o = some z →
      RoleA z ∧ has z DOWN = false ∧ PathIn (reEdgePod p) z ∧ FromIp z ip
  | .xeA, _, o | .xaC, _, o => o = none
  | .aE, ip, o => ∀ z, o = some z → RoleXE z ∧ FromIp z ip
  | .aC p i, ip, o => ∀ z, o = some z →
      RoleC z ∧ PathIn (reAEPod p) z ∧ PathIn (reIdx i) z ∧ FromIp z ip
  | .cA p _, ip, o => ∀ z, o = some z →
      RoleA z ∧ has z DOWN = true ∧ PathAny reCAEPod (podsExcept p) z ∧ FromIp z ip
  | .dOeA _ x, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ PathIn (reEdgeIdx x) z
  | .dAEn _ _, ip, o | .dAEf _ _, ip, o | .dAC _ _, ip, o | .dCA _ _, ip, o =>
      ∃ z, o = some z ∧ z.nextHop = .ip ip

def Err : Lbl → String → Prop
  | .dOeA _ _, _ | .dAEn _ _, _ | .dAEf _ _, _ | .dAC _ _, _ | .dCA _ _, _ => False
  | _, _ => True

/-! ## The table of links of a network -/

/-- The tier of router `u` of `N`, from its hostname: 0 edge, 1 aggregation, 2 core. -/
def tierOf (N : Network) (u : Nat) : Nat :=
  match N.routers[u]? with
  | some r => (tier r.config.hostname).getD 3
  | none => 3

/-- The two numbers of a hostname `edge<p>_<x>` or `aggr<p>_<i>`. -/
def numsOf (N : Network) (u : Nat) : Nat × Nat :=
  match N.routers[u]? with
  | some r =>
    match (r.config.hostname.drop 4).toString.splitOn "_" with
    | [a, b] => (a.toNat!, b.toNat!)
    | _ => (0, 0)
  | none => (0, 0)

/-- The community literals the tests of a residual program read, rendered. -/
def condsText : Tree Bool → String
  | .ite c t f => toString (repr c) ++ condsText t ++ condsText f
  | .act _ k => condsText k
  | _ => ""

/-- The communities the actions of a residual program write, rendered. -/
def actsText : Tree Bool → String
  | .ite _ t f => actsText t ++ actsText f
  | .act a k => toString (repr a) ++ actsText k
  | _ => ""

def mentions (s : String) (t : Nat) : Bool := (s.splitOn (toString (4266393600 + t))).length > 1

/-- The tenants (1 to 4) a link's policies test: the tenants it is closed to. -/
def closedOf (tens : List Nat) (L : LinkRes) : List Nat :=
  let s := condsText L.exp ++ (match L.impPolicy with | some t => condsText t | none => "")
  tens.filter (mentions s)

/-- The tenants (1 to 4) a link's export policy tags routes with. -/
def addsOf (tens : List Nat) (L : LinkRes) : List Nat := tens.filter (mentions (actsText L.exp))

/-- The configuration of router `u`. -/
def cfgOf (N : Network) (u : Nat) : Configuration := (N.routers[u]?.map (·.config)).getD default

/-- The residual of the link of `v` from `u` over session `s` (seen from `v`). -/
def resOf (N : Network) (u v : Nat) (s : Bgp.Session) : LinkRes :=
  resolveLink none (cfgOf N u) (cfgOf N v) s

/-- The labels of the link of `v` from `u` over session `s`, with whether each is about the
main-RIB export. -/
def labelsOf (tens : List Nat) (N : Network) (u v : Nat) (s : Bgp.Session) : List (Bool × Lbl) :=
  let L := resOf N u v s
  let m := closedOf tens L
  let (pu, iu) := numsOf N u
  let (pv, iv) := numsOf N v
  match tierOf N u, tierOf N v with
  | 0, 1 =>
    let ts := tens.filter (!(addsOf tens L).contains ·)
    [(false, .xeA), (false, .dOeA m iu), (false, .oeA pu), (true, .oeM pu)] ++
      ts.flatMap fun t => [(false, .tn t), (true, .tnM t)]
  | 1, 0 => [(false, .aE), (false, .dAEn m iv), (false, .dAEf m pv)] ++
      tens.map fun t => (false, .tn t)
  | 1, 2 => [(false, .aC pu iu), (false, .xaC), (false, .dAC m pu)] ++
      tens.map fun t => (false, .tn t)
  | 2, 1 => [(false, .cA pv iv), (false, .dCA m pv)] ++ tens.map fun t => (false, .tn t)
  | _, _ => []

/-- The specifications of the links into router `v`. -/
def specsInto (tens : List Nat) (N : Network) (v : Router) : List (LinkSpec Lbl) :=
  v.bgpLinks.toList.flatMap fun l =>
    (labelsOf tens N l.sender v.index l.session).map fun (main, label) =>
      { sender := l.sender, receiver := v.index, session := l.session, main, label }

def tableOf (tens : List Nat) (N : Network) : LinkTable Lbl where
  net := none
  cfg := cfgOf N
  links := N.routers.toList.flatMap (specsInto tens N)
  Pre := Pre
  Post := Post
  Err := Err

/-- The lemmas `link_classes` unfolds the conditions with. -/
theorem containsAs_nil (a : Nat) : Bgp.AsPath.containsAs #[] a = false := by
  simp [Bgp.AsPath.containsAs]

end FatTree.Sol
