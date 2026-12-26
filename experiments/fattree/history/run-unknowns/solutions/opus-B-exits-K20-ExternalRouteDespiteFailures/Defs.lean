import experiments.fattree.runs.trial.Graph

/-!
# The invariant and the converged predicates
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The AS path of `r` has no AS of a router of tier at most `t`. -/
def AsOk (t : Nat) (r : Route) : Prop := ∀ s ∈ r.asPath, ∀ a ∈ s.asns, asBlocked t a = false

/-- A route for the prefix, as router `v` may hold it. -/
def Good (S : List Nat) (v : Fin n) (r : Route) : Prop :=
  r.bgp.isSome ∧ r.nonRouting = false ∧ r.generated = false ∧
  (communitiesOf r).contains externalTag = true ∧ ForTenants S r ∧
  ((communitiesOf r).contains downTag = true ↔ tierOf v < 2) ∧
  (communitiesOf r).contains Bgp.noExport = false ∧
  (communitiesOf r).contains Bgp.noAdvertise = false ∧
  AsOk (tierOf v) r

/-- The invariant: every best path for `p` is good. -/
def Inv (p : Prefix) (S : List Nat) (v : Fin n) (X : RouterState) : Prop :=
  AllFwd X ∧ (∀ r ∈ X.bgpBest, r.network = p → Good S v r) ∧ (∀ r ∈ X.main, r.network = p → Good S v r)

/-- The addresses a router must resolve: its neighbors' and its peers' outside. -/
def ConnOk (v : Fin n) (X : RouterState) : Prop :=
  (∀ l ∈ (routerAt network v).bgpLinks,
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (∀ e ∈ (routerAt network v).externalPeers, Bgp.resolvable (Rib.ofRoutes X.main) e.1 = true)

/-- The router selects an active route for `p`. -/
def HasRoute (p : Prefix) (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = p ∧ (Rib.ofRoutes X.main).isActive r = true

def Q (p : Prefix) (v : Fin n) : P → RouterState → Prop
  | .conn, X => ConnOk v X
  | .route, X => HasRoute p X

/-- What the routers receive from outside. -/
abbrev Adm (p : Prefix) (S : List Nat) (W : List (Fin n)) := Announced network p S W

end FatTree.Exits.K20.Trial
