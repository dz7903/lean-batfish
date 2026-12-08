import experiments.fattree.spec.Spec

/-!
# V. Every router reaches the destination along a valley-free path

**Purpose.** Routes in a fat tree should follow valley-free paths: from the destination up
toward the cores, then down to the router, never down and up again. A valley path makes a
lower-tier router carry transit traffic between higher-tier ones, which the fabric is not
built for.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`), or under the policy `open` anything (`Open`).

**Requirement (eventually, forever).** Every router selects a BGP route for the destination
(`edge0_0`'s server subnet 10.0.0.0/24), and every route it selects for the destination is
valley-free (`ValleyFree`): the path from the origin through the ASes of its AS path to the
router climbs the tiers and then descends.
-/

namespace FatTree.ValleyFree

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, (∃ r, Selects (X i) r) ∧ ∀ r, Selects (X i) r → FatTree.ValleyFree N i r

end FatTree.ValleyFree
