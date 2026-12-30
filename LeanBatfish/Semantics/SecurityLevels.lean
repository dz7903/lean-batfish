import LeanBatfish.Semantics.Ipsec

/-!
# Security levels: the tunnels between inner networks

A network may join *inner networks* at several sites, each behind an *inner gateway* and each
at a security level. The level is a label: a site may have several inner networks, at the same
level or at different ones, and need not have every level. This file says, of the devices'
configurations, that the inner gateways are joined level by level:

> Every inner gateway has an IPsec tunnel set up with an inner gateway of the same level at each
> other site that has one (`SameLevelTunnels`).

One such gateway at each site is enough. Two inner networks of one level may be kept apart on
purpose, as in Figure 5 of the NSA's *Multi-Site Connectivity Capability Package* (v1.3.0), so
the property does not ask for a tunnel between every two gateways of a level.

A tunnel is *set up* (`TunnelSetup`) when two peer configurations, one on each gateway, name
each other and Batfish's negotiation (`Ipsec.topology`) succeeds from both ends on a proposal
that encrypts. That is a property of the configurations; whether the tunnel comes up also
depends on routing, which `LeanBatfish.Model` decides.
-/

namespace LeanBatfish.Ipsec

/-! ## Tunnels -/

/-- The session is established, on a proposal that encrypts. -/
def Session.protects (s : Session) : Bool := s.established.any (·.encrypts)

/-- Devices `g` and `h` have an IPsec tunnel set up: a peer configuration of `g` and one of `h`
name each other, and each, as the initiator, establishes a session with the other that
encrypts.

Both sessions must be between the same two peer configurations. When a device has several peers
at one address, Batfish pairs an initiator with all of them, so a session from `g` alone could
be with a peer configuration of `h` that is meant for a third device. -/
def TunnelSetup (configs : Array Configuration) (g h : String) : Prop :=
  ∃ e ∈ topology configs, ∃ f ∈ topology configs,
    e.initiator.host = g ∧ e.responder.host = h ∧
    f.initiator = e.responder ∧ f.responder = e.initiator ∧
    e.session.protects = true ∧ f.session.protects = true

/-! ## Inner networks and their levels -/

/-- An inner network: the device that is its inner gateway, its site and its security level. -/
structure InnerNetwork (Site Level : Type) where
  gateway : String
  site : Site
  level : Level
  deriving DecidableEq, Repr

variable {Site Level : Type}

/-- Every inner gateway has an IPsec tunnel set up with an inner gateway of the same level at each
other site that has one. Here `b` only says which site: one with an inner network at the level of
`a`. The tunnel may be with the gateway of another such network of that site, `c`. -/
def SameLevelTunnels (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Prop :=
  ∀ a ∈ nets, ∀ b ∈ nets, a.site ≠ b.site → a.level = b.level →
    ∃ c ∈ nets, c.site = b.site ∧ c.level = a.level ∧ TunnelSetup configs a.gateway c.gateway

/-- Every site has an inner network at every level that some site has. Then `SameLevelTunnels`
gives each inner gateway a tunnel to every other site. -/
def LevelsEverywhere (nets : List (InnerNetwork Site Level)) : Prop :=
  ∀ a ∈ nets, ∀ b ∈ nets, ∃ c ∈ nets, c.site = b.site ∧ c.level = a.level

end LeanBatfish.Ipsec
