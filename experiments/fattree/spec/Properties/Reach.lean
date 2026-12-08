import experiments.fattree.spec.Spec

/-!
# R. Every router reaches the destination

**Purpose.** In a data center every router must be able to reach every server subnet. This
property asks it of one subnet, the destination: `edge0_0`'s server subnet 10.0.0.0/24.

**Setting.** The fat tree as configured. What the routers receive from outside is the
challenge's: nothing (`Quiet`), or under the policy `open` anything (`Open`).

**Requirement (eventually, forever).** Every router selects a BGP route for the destination.
-/

namespace FatTree.Reach

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, ∃ r, Selects (X i) r

end FatTree.Reach
