import experiments.fattree.spec.Spec

/-!
# Every edge router reaches the destination

**Purpose.** Servers behind different edge routers talk to each other, so every edge router
must have a route to every server subnet. The requirement is about one destination `d`; the
challenges ask it of the server subnets of all the edge routers.

**Setting.** The fat tree as configured; the routers receive nothing from outside (`Quiet`).

**Requirement (eventually, forever).** Every edge router selects a BGP route for `d`.
-/

namespace FatTree.Reach

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`, for the destination `d`. -/
def Requirement (N : Network) (d : Prefix) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, IsEdge N i → ∃ r, Selects (X i) d r

end FatTree.Reach
