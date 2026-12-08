import experiments.fattree.spec.Spec

/-!
# VF. Edge routers reach the destination along valley-free paths when links fail

**Purpose.** V (`ValleyFree`) with failed links, as in RF (`ReachDespiteFailures`): link
failures must neither cut edge routers off nor push any router onto a valley path.

**Failures.** Any set `F` of at most `k/2 - 1` links (`Link`) fails, as in RF: 1 for 4 pods,
5 for 12 pods, 9 for 20 pods and 19 for 40 pods.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`), or under the policy `open` anything (`Open`).

**Requirement (eventually, forever), for every such set of failed links.** Every edge router
selects a BGP route for the destination (`edge0_0`'s server subnet 10.0.0.0/24), and every
route that any router selects for the destination is valley-free (`ValleyFree`).
-/

namespace FatTree.ValleyFreeDespiteFailures

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, IsEdge N i → ∃ r, Selects (X i) r) ∧
  ∀ i r, Selects (X i) r → FatTree.ValleyFree N i r

end FatTree.ValleyFreeDespiteFailures
