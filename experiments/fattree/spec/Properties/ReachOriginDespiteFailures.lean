import experiments.fattree.spec.Spec

/-!
# RF, in an open network. Edge routers reach the destination when links fail

**Purpose.** RF (`ReachDespiteFailures`) for a fabric with BGP neighbors outside it, as R is
restated in `ReachOrigin`: neither link failures nor anything announced from outside may cut
an edge router off the destination, or make any router take a route for it that `edge0_0` did
not originate.

**Failures.** Any set `F` of at most `k/2 - 1` links (`Link`) between routers of the fabric
fails, as in RF: 1 for 4 pods, 5 for 12 pods, 9 for 20 pods and 19 for 40 pods.

**Setting.** The fat tree as configured, and anything from outside (`Open`).

**Requirement (eventually, forever), for every such set of failed links.** Every edge router
selects a BGP route for the destination (`edge0_0`'s server subnet 10.0.0.0/24), and every
route that any router selects for the destination was originated by `edge0_0` (`FromOrigin`).
-/

namespace FatTree.ReachOriginDespiteFailures

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, IsEdge N i → ∃ r, Selects (X i) r) ∧ ∀ i r, Selects (X i) r → FromOrigin r

end FatTree.ReachOriginDespiteFailures
