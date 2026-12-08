import experiments.fattree.spec.Spec

/-!
# R, in an open network. Every router reaches the destination, whatever comes from outside

**Purpose.** R (`Reach`) for a fabric with BGP neighbors outside it. A neighbor may announce
anything, also the destination itself, with any AS path. A router that selected such a route
would have a route for the destination and still send its traffic out of the fabric. So the
property asks for more than a route: the routes a router selects for the destination are
those `edge0_0` originated.

**Setting.** The fat tree as configured, and anything from outside (`Open`): at every update
each neighbor outside the network announces any routes.

**Requirement (eventually, forever).** Every router selects a BGP route for the destination
(`edge0_0`'s server subnet 10.0.0.0/24), and every route it selects for the destination was
originated by `edge0_0` (`FromOrigin`).
-/

namespace FatTree.ReachOrigin

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`. -/
def Requirement (N : Network) (X : Fin N.size → RouterState) : Prop :=
  ∀ i, (∃ r, Selects (X i) r) ∧ ∀ r, Selects (X i) r → FromOrigin r

end FatTree.ReachOrigin
