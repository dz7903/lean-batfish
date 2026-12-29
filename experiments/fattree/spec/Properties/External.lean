import experiments.fattree.spec.Spec

/-!
# Branch routers reach what the WAN announces

**Purpose.** Offices reach the internet through the gateways. Which
prefixes are announced, and over which AS paths, is not known when the network is configured, and
the links are closed to some of the traffic: by the class of the AS path, the class of the destination, the
service, or two of them together. The requirement asks that every
branch router has a route anyway, and that the routes stay what they are.

**Setting.** A prefix `p` outside the network (`External`), in class `d` of the 4 classes of destinations
(`InDest`), is announced with AS paths of class `t`, one of the 4, for service `s`, one of the 3, at every
gateway (`Announced`).

**Requirement (eventually, forever).** Every branch router selects a BGP route for `p`; and every
route that any router selects for `p` carries `externalTag`, so that no gateway sends it back to the
WAN, is of class `t` (`OfClass`), and is for service `s` (`OfService`).
-/

namespace Company.External

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`, for the prefix `p` announced with
AS paths of class `t` for service `s`. -/
def Requirement (N : Network) (p : Prefix) (t s : Nat) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, IsBranch N i → ∃ r, Selects (X i) p r) ∧
  ∀ i r, Selects (X i) p r → (communitiesOf r).contains externalTag = true ∧ OfClass t r ∧
    OfService s r

end Company.External
