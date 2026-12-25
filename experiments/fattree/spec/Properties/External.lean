import experiments.fattree.spec.Spec

/-!
# Edge routers reach what the WAN announces

**Purpose.** Servers reach destinations outside the data center through the cores. Which
prefixes are announced, by whom and with which attributes is not known when the network is
configured, and the tenants an announcement is for decide which links its routes may cross. The
requirement asks that every edge router has a route anyway, and that the routes keep the
communities that the policies rely on.

**Setting.** A prefix `p` outside the fabric (`External`) is announced for the tenants `S`, one or
two of the 8, at every core except those in `W` (`Announced`).

**Requirement (eventually, forever).** Every edge router selects a BGP route for `p`; and every
route that any router selects for `p` carries `externalTag`, so that no core sends it back to the
WAN, and is for the tenants `S` (`ForTenants`).
-/

namespace FatTree.External

open LeanBatfish LeanBatfish.Model

/-- The requirement on the states of the routers of network `N`, for the prefix `p` announced for
the tenants `S`. -/
def Requirement (N : Network) (p : Prefix) (S : List Nat) (X : Fin N.size → RouterState) : Prop :=
  (∀ i, IsEdge N i → ∃ r, Selects (X i) p r) ∧
  ∀ i r, Selects (X i) p r → (communitiesOf r).contains externalTag = true ∧ ForTenants S r

end FatTree.External
