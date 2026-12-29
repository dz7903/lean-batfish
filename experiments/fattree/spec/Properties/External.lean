import experiments.fattree.spec.Spec

/-!
# Branch routers reach what the WAN announces

**Purpose.** Offices reach the internet through the gateways. Which
prefixes are announced, and over which AS paths, is not known when the network is configured, and
the class of the AS path decides which links a route may cross. The requirement asks that every
branch router has a route anyway, and that the routes stay in their class.

**Setting.** A prefix `p` outside the network (`External`) is announced with AS paths of class `t`, one
of the 6, at every gateway (`Announced`).

**Requirement (eventually, forever).** Every branch router selects a BGP route for `p`; and every
route that any router selects for `p` carries `externalTag`, so that no gateway sends it back to the
WAN, and is of class `t` (`OfClass`).
-/

namespace Company.External

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`, for the prefix `p` announced with
AS paths of class `t`. -/
def Requirement (N : Network) (p : Prefix) (t : Nat) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, IsBranch N i → ∃ r, Selects (X i) p r) ∧
  ∀ i r, Selects (X i) p r → (communitiesOf r).contains externalTag = true ∧ OfClass t r

end Company.External
