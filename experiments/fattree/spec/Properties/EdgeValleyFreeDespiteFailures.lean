import experiments.fattree.spec.Spec

/-!
# VF, between edge routers. Edge routers keep valley-free paths when links fail

**Purpose.** V between edge routers (`EdgeValleyFree`) with failed links, as in RF
(`ReachDespiteFailures`): link failures must neither cut edge routers off nor push them onto
valley paths. With no routing policy a failed link can push an aggregation router or a core
onto a valley path, so the property is asked of the edge routers only.

**Failures.** Any set `F` of at most `k/2 - 1` links (`Link`) fails, as in RF: 1 for 4 pods,
5 for 12 pods, 9 for 20 pods and 19 for 40 pods.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`).

**Requirement (eventually, forever), for every such set of failed links.** Every edge router
selects a BGP route for the destination (`edge0_0`'s server subnet 10.0.0.0/24), and every
route an edge router selects for the destination is valley-free (`ValleyFree`).
-/

namespace FatTree.EdgeValleyFreeDespiteFailures

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, IsEdge N i → (∃ r, Selects (X i) r) ∧ ∀ r, Selects (X i) r → FatTree.ValleyFree N i r

end FatTree.EdgeValleyFreeDespiteFailures
