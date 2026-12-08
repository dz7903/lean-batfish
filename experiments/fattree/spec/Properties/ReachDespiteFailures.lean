import experiments.fattree.spec.Spec

/-!
# RF. Every edge router reaches the destination when links fail

**Purpose.** Servers sit behind edge routers, and a data center must keep them reachable when
links fail. This property asks that the edge routers keep reaching the destination when any
`k/2 - 1` links fail.

**Failures.** Any set `F` of at most `k/2 - 1` links (`Link`) fails: on each, in both
directions, what a router reads of its neighbor may stay old forever or come back from time
to time (`EventuallyStableExcept (bothWays F)`). The challenges fix `k/2 - 1`: 1 for 4 pods,
5 for 12 pods, 9 for 20 pods and 19 for 40 pods.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`), or under the policy `open` anything (`Open`).

**Requirement (eventually, forever), for every such set of failed links.** Every edge router
selects a BGP route for the destination (`edge0_0`'s server subnet 10.0.0.0/24).
-/

namespace FatTree.ReachDespiteFailures

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, IsEdge N i → ∃ r, Selects (X i) r

end FatTree.ReachDespiteFailures
