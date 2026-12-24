import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOrigin
import LeanBatfishLib

/-!
# Interfaces of the fat tree with 4 pods, policy `open`, for the destination `10.0.0.0/24`

Routers by index: aggregation `0..7` (`aggr<p>_<i>` is `2p+i`), cores `8..11`, edges `12..19`
(`edge<p>_<x>` is `12+2p+x`). Roles: `edge0_0` (0), aggregation routers of pod 0 (1), cores (2),
other aggregation routers (3), other edge routers (4).
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The block: the destination prefix. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The role of router `i`. -/
def role (i : Nat) : Nat :=
  if i = 12 then 0
  else if i < 2 then 1
  else if i < 8 then 3
  else if i < 12 then 2
  else 4

/-- The community `65000:1`, which marks routes that went down a link. -/
def down : Community := .standard 4259840001

def reA0 : Regex := re% "^4200000200$"
def reCore : Regex := re% "^(4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"
def reAggr : Regex :=
  re% "^420010000[0-3] (4200000100|4200000101 4200000101 4200000101 4200000101) 4200000200$"
def reEdge : Regex := re% "(^| )4200000200$"

/-- The BGP routes of role `k` for the destination, by their attributes. -/
def IfaceBgp (k : Nat) (r : Route) : Prop :=
  match k with
  | 0 => ∃ a, r.bgp = some a ∧ a.asPath.render = "" ∧ a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false ∧
      r.generated = false
  | 1 => ∃ a, r.bgp = some a ∧ a.asPath.render = "4200000200" ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ r.generated = false
  | 2 => ∃ a, r.bgp = some a ∧ (a.asPath.render = "4200000100 4200000200" ∨
      a.asPath.render = "4200000101 4200000101 4200000101 4200000101 4200000200") ∧
      a.communities.contains down = false ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ r.generated = false
  | 3 => ∃ a, r.bgp = some a ∧ reAggr.find a.asPath.render = true ∧
      reEdge.find a.asPath.render = true ∧
      a.communities.contains down = true ∧ a.communities.contains Bgp.noAdvertise = false ∧
      a.communities.contains Bgp.noExport = false ∧ r.nonRouting = false ∧ r.generated = false
  | _ => ∃ a, r.bgp = some a ∧ reEdge.find a.asPath.render = true ∧ r.generated = false

/-- The routes of role `k` for the destination: at `edge0_0` also its connected route, which
has no BGP attributes. -/
def Iface (k : Nat) (r : Route) : Prop :=
  (k = 0 ∧ r.bgp = none ∧ r.generated = false) ∨ IfaceBgp k r

end FatTree.Open.K4.Trial

namespace FatTree.Open.K4.Trial

open LeanBatfish

/-- The destination, as a literal. -/
theorem dst_eq : FatTree.dst = ⟨⟨167772160⟩, 24⟩ := by decide

end FatTree.Open.K4.Trial
