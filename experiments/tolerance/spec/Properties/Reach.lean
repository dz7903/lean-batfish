import experiments.tolerance.spec.Spec

/-!
# Every edge router reaches the destination

**Purpose.** Servers sit behind edge routers, and a data center must keep them reachable when
links fail. How many failed links a network survives depends on its routing policy: here every
link is closed to some tenants, so a route has fewer paths than the fat tree has links. This
property asks it of one subnet, the destination: `edge0_0`'s server subnet 10.0.0.0/24.

**Setting.** The fat tree as configured; the routers receive nothing from outside (`Quiet`).

**Requirement (eventually, forever).** Every edge router selects a BGP route for the
destination.

**Fault tolerance.** The network tolerates `f` failed links for this requirement
(`Tolerates network (Reach.Requirement network) f`) if the requirement holds, eventually and
forever, whichever links fail, as long as they are at most `f`. The network's *fault tolerance*
is the largest such `f`: it tolerates `f` failed links and does not tolerate `f + 1`.
-/

namespace Tolerance.Reach

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : N.system.States) : Prop :=
  ∀ i, IsEdge N i → ∃ r, Selects (X i) r

end Tolerance.Reach
