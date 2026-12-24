import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Interfaces and converged predicates, for the fat trees under the policy `plain`

The routers fall into classes by their distance from `edge0_0`, the origin of the destination:

| class | routers | distance |
| ---: | --- | ---: |
| 0 | `edge0_0` | 0 |
| 1 | `aggr0_i` | 1 |
| 2 | `core<c>` | 2 |
| 3 | `edge0_x`, `x ≠ 0` | 2 |
| 4 | `aggr<p>_i`, `p ≠ 0` | 3 |
| 5 | `edge<p>_x`, `p ≠ 0` | 4 |

A router's interface (`Iface`) says what it may hold for the destination: a BGP route learned
over eBGP at least as long as the router's distance,
and of the shortest paths' shape when it is that long. `Good` is the shortest-path route.
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The class of a router, by its hostname. -/
def clsOf (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "edge0_" then 3
  else if h.startsWith "aggr" then 4
  else 5

/-- The distance of a class from the origin. -/
def dist : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | _ => 4

/-- Shortest paths at distance 1. -/
def re1 : Regex := re% "^4200000200$"
/-- Shortest paths at distance 2: through an aggregation router of pod 0. -/
def re2 : Regex := re% "^42000001[0-9][0-9] 4200000200$"
/-- Shortest paths at distance 3: through a core. -/
def re3 : Regex := re% "^42001[0-9][0-9][0-9][0-9][0-9] 42000001[0-9][0-9] 4200000200$"
/-- Shortest paths at distance 4: through an aggregation router of another pod (its AS is not
needed). -/
def re4 : Regex := re% "^[0-9]+ 42001[0-9][0-9][0-9][0-9][0-9] 42000001[0-9][0-9] 4200000200$"

/-- The shape of shortest paths of a class. -/
def shape (c : Nat) (s : String) : Prop :=
  match c with
  | 1 => re1.find s = true
  | 2 => re2.find s = true
  | 3 => re2.find s = true
  | 4 => re3.find s = true
  | _ => re4.find s = true

/-- The path has the origin's AS. -/
def HasOrigin (p : AsPath) : Prop := Bgp.AsPath.containsAs p 4200000200 = true

theorem hasOrigin_prepend (a : Nat) (p : AsPath) :
    HasOrigin (#[AsSet.single a] ++ p) = (a = 4200000200 ∨ HasOrigin p) := by
  simp [HasOrigin, AsPath.containsAs_prepend]

theorem containsAs_of_hasOrigin {p : AsPath} (h : HasOrigin p) :
    Bgp.AsPath.containsAs p 4200000200 = true := h

/-- A route `edge0_0` originates for the destination. -/
def Orig (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.generated = false ∧ r.metric = 0 ∧ r.nonRouting = true ∧
    ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ a.asPath.length = 0 ∧ a.receivedFrom = .self ∧ a.weight = 32768 ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- `edge0_0`'s connected route for the destination. -/
def Conn (r : Route) : Prop :=
  r.protocol = .connected ∧ r.bgp = none ∧ r.generated = false ∧ r.metric = 0 ∧
    r.nonRouting = false

/-- A route learned over eBGP, of a router of class `c`. -/
def Learned (c : Nat) (r : Route) : Prop :=
  r.protocol = .bgp ∧ r.admin = 20 ∧ r.metric = 0 ∧ r.nonRouting = false ∧ r.generated = false ∧
    ∃ a, r.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100 ∧
      a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.originMechanism = .learned ∧
      HasOrigin a.asPath ∧ a.asPath.length ≥ dist c ∧ (a.asPath.length = dist c → shape c a.asPath.render)

/-- The interface of a class. -/
def Iface (c : Nat) (r : Route) : Prop :=
  if c = 0 then Conn r ∨ Orig r else Learned c r

/-- The routes a router of class `c` selects once converged. -/
def Good (c : Nat) (r : Route) : Prop :=
  if c = 0 then Orig r else
  Learned c r ∧ ∃ a, r.bgp = some a ∧ a.asPath.length = dist c

/-- Where a route was learned from. -/
def rfOf (r : Route) : Option ReceivedFrom := r.bgp.map (·.receivedFrom)

end FatTree.Plain.Trial
