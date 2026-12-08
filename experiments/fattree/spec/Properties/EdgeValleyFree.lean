import experiments.fattree.spec.Spec

/-!
# V, between edge routers. Edge routers reach the destination along valley-free paths

**Purpose.** Servers sit behind edge routers, so the paths that carry traffic between servers
are those of the edge routers. They should be valley-free: from the destination up toward the
cores, then down to the edge router, never down and up again. This is V (`ValleyFree`) asked
of the routes of the edge routers only. A fabric with no routing policy meets it, although
its aggregation routers and cores may take valley paths.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`).

**Requirement (eventually, forever).** Every router selects a BGP route for the destination
(`edge0_0`'s server subnet 10.0.0.0/24), and every route an edge router selects for the
destination is valley-free (`ValleyFree`).
-/

namespace FatTree.EdgeValleyFree

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, ∃ r, Selects (X i) r) ∧
  ∀ i, IsEdge N i → ∀ r, Selects (X i) r → FatTree.ValleyFree N i r

end FatTree.EdgeValleyFree
