import experiments.fattree.runs.trial.Topo

/-!
# Interfaces: the routes for the prefix each tier may hold

Stated on a route's attributes, for the solver: communities by membership of literal
communities, the AS path by regexes on its rendering.

* At a core: learned from the WAN, so marked external (`65003:1`), not marked down
  (`65000:1`), and no AS of the fabric (`42xxxxxxxx`) on its path.
* At an aggregation router: external, down, and no AS of an aggregation or edge router
  (`42000xxxxx`) on its path.
* At an edge router: external and down.

and in each case a BGP route (not generated), routing. The tenants are tracked one at a time
(`tenantIs`).
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model

/-- `65003:1`. -/
def extC : Community := .standard 4260036609
/-- `65000:1`. -/
def downC : Community := .standard 4259840001
/-- `65100:t`. -/
def tenC : Nat → Community
  | 1 => .standard 4266393601 | 2 => .standard 4266393602 | 3 => .standard 4266393603
  | 4 => .standard 4266393604 | 5 => .standard 4266393605 | 6 => .standard 4266393606
  | 7 => .standard 4266393607 | 8 => .standard 4266393608 | _ => .standard 0

/-- An AS of the fabric: ten digits starting with `42`. -/
def reFab : Regex := re% "42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]"
/-- An AS of an aggregation or edge router: ten digits starting with `42000`. -/
def reLow : Regex := re% "42000[0-9][0-9][0-9][0-9][0-9]"

/-- The attributes a route of tier `k` (2 core, 1 aggregation, 0 edge) may have. -/
def AttrsOk : Nat → BgpAttrs → Prop
  | 2, a => a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains extC = true ∧ a.communities.contains downC = false ∧
      Regex.find reFab a.asPath.render = false
  | 1, a => a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains extC = true ∧ a.communities.contains downC = true ∧
      Regex.find reLow a.asPath.render = false
  | _, a => a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
      a.communities.contains extC = true ∧ a.communities.contains downC = true

/-- A route router of tier `k` may hold for the prefix, as far as the tenants go. -/
def Base (k : Nat) (r : Route) : Prop :=
  r.nonRouting = false ∧ r.generated = false ∧ ∃ a, r.bgp = some a ∧ AttrsOk k a

/-- Route `r` carries tenant `t`'s community exactly when `b`. -/
def TenantIs (t : Nat) (b : Bool) (r : Route) : Prop :=
  ∃ a, r.bgp = some a ∧ a.communities.contains (tenC t) = b

end FatTree.Exits.K40.Trial
