import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 40 pods, policy `plain`

Routers are sorted into kinds by their position relative to `edge0_0`, the origin of the
destination `10.0.0.0/24`:

| kind | routers | distance `dist` |
| ---: | --- | ---: |
| 0 | `edge0_0` | 0 |
| 1 | `aggr0_*` | 1 |
| 2 | `core*` | 2 |
| 3 | `edge0_*` (not `edge0_0`) | 2 |
| 4 | `aggr<p>_*`, `p ≠ 0` | 3 |
| 5 | `edge<p>_*`, `p ≠ 0` | 4 |

The interface of a router of kind `k ≠ 0` (`Iface k`): a learned eBGP route (weight 0, local
preference 100), whose AS path is at least `dist k` long, ends with `edge0_0`'s AS, and, when
exactly `dist k` long, is a shortest path of the fat tree, given by the regex `shape k` on its
rendering. `edge0_0` holds only routes with an empty AS path.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The AS path ends with `edge0_0`'s AS. -/
def reEnd : Regex := re% "(^| )4200000200$"
/-- Shortest paths at the aggregation routers of pod 0. -/
def reA0 : Regex := re% "^4200000200$"
/-- Shortest paths at the cores and at the edge routers of pod 0. -/
def reC : Regex := re% "^42000001[01][0-9] 4200000200$"
/-- Shortest paths at the aggregation routers of the other pods. -/
def reAP : Regex := re% "^4200100[0-3][0-9][0-9] 42000001[01][0-9] 4200000200$"
/-- Shortest paths at the edge routers of the other pods. -/
def reEP : Regex :=
  re% "^42000[0-3][0-9]1[01][0-9] 4200100[0-3][0-9][0-9] 42000001[01][0-9] 4200000200$"

/-- The kind of a router, by its hostname. -/
def kindOfHost (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 3
  else if h.startsWith "aggr" then 4
  else 5

/-- The kind of router `i` of the network. -/
def kind (i : Nat) : Nat := kindOfHost (network.routers[i]!.config.hostname)

/-- The distance of a kind to `edge0_0`. -/
def dist : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | _ => 4

/-- The route carries neither of the communities that stop its export. -/
def NoStop (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- A learned route at distance at least `d`, ending at the origin, of shape `sh` when exactly
`d` long. -/
def IfX (d : Nat) (sh : Regex) (r : Route) : Prop :=
  r.generated = false ∧ r.protocol = .bgp ∧ ∃ a, r.bgp = some a ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned ∧ NoStop a ∧ d ≤ a.asPath.length ∧
    Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    (a.asPath.length = d → Regex.find sh a.asPath.render = true)

/-- The interface of a kind. -/
def Iface : Nat → Route → Prop
  | 0 => fun r => r.generated = false ∧ ∀ a, r.bgp = some a → a.asPath.render = "" ∧ NoStop a
  | 1 => IfX 1 reA0
  | 2 => IfX 2 reC
  | 3 => IfX 2 reC
  | 4 => IfX 3 reAP
  | _ => IfX 4 reEP

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-! Equations of `Iface`, stated once so that the solver's tactics unfold it without
generating equation lemmas. -/
theorem iface0 : Iface 0 = fun r => r.generated = false ∧ ∀ a, r.bgp = some a → a.asPath.render = "" ∧ NoStop a := rfl
theorem noStop_def (a : BgpAttrs) : NoStop a = (a.communities.contains Bgp.noAdvertise = false ∧
    a.communities.contains Bgp.noExport = false) := rfl
theorem iface1 : Iface 1 = IfX 1 reA0 := rfl
theorem iface2 : Iface 2 = IfX 2 reC := rfl
theorem iface3 : Iface 3 = IfX 2 reC := rfl
theorem iface4 : Iface 4 = IfX 3 reAP := rfl
theorem iface5 : Iface 5 = IfX 4 reEP := rfl
theorem ifX_def (d : Nat) (sh : Regex) (r : Route) : IfX d sh r =
    (r.generated = false ∧ r.protocol = .bgp ∧ ∃ a, r.bgp = some a ∧ a.weight = 0 ∧
    a.localPreference = 100 ∧ a.originMechanism = .learned ∧ NoStop a ∧ d ≤ a.asPath.length ∧
    Bgp.AsPath.containsAs a.asPath 4200000200 = true ∧
    (a.asPath.length = d → Regex.find sh a.asPath.render = true)) := rfl

end FatTree.Plain.K40.Sol
