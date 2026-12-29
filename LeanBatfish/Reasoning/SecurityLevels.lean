import LeanBatfish.Semantics.Ipsec

/-!
# Security levels: the tunnels between inner networks

A network may join *inner networks* at several sites, each behind an *inner gateway* and each
at a security level. The level is a label: a site may have several inner networks, at the same
level or at different ones, and need not have every level. This file says, of the devices'
configurations, that the inner gateways are joined level by level:

> Every inner gateway has an IPsec tunnel set up with every inner gateway of the same level at
> another site (`SameLevelTunnels`).

A tunnel is *set up* (`TunnelSetup`) when two peer configurations, one on each gateway, name
each other and Batfish's negotiation (`Ipsec.topology`) succeeds from both ends on a proposal
that encrypts. That is a property of the configurations; whether the tunnel comes up also
depends on routing, which `LeanBatfish.Model` decides.

For given configurations and labels, `SameLevelTunnels` is decided by computation. For any
number of sites, levels and inner networks it follows from a condition on each gateway alone
(`sameLevelTunnels_of_follows`): that the gateway follows a common plan (`Plan`), which fixes
the gateways' addresses, the key of each pair of them, and the algorithms. Nothing is assumed
of the other devices of the network, or of what else the gateways are configured with.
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

instance (configs : Array Configuration) (g h : String) : Decidable (TunnelSetup configs g h) :=
  inferInstanceAs (Decidable (∃ e ∈ topology configs, ∃ f ∈ topology configs, _))

theorem TunnelSetup.symm {configs : Array Configuration} {g h : String}
    (t : TunnelSetup configs g h) : TunnelSetup configs h g := by
  obtain ⟨e, he, f, hf, rfl, rfl, h1, h2, h3, h4⟩ := t
  exact ⟨f, hf, e, he, by rw [h1], by rw [h2], h2.symm, h1.symm, h4, h3⟩

/-! ## Inner networks and their levels -/

/-- An inner network: the device that is its inner gateway, its site and its security level. -/
structure InnerNetwork (Site Level : Type) where
  gateway : String
  site : Site
  level : Level
  deriving DecidableEq, Repr

variable {Site Level : Type}

/-- Two inner networks a tunnel must join: at different sites, at the same level. -/
def InnerNetwork.Mates (a b : InnerNetwork Site Level) : Prop := a.site ≠ b.site ∧ a.level = b.level

instance [DecidableEq Site] [DecidableEq Level] (a b : InnerNetwork Site Level) :
    Decidable (a.Mates b) := inferInstanceAs (Decidable (_ ∧ _))

theorem InnerNetwork.Mates.symm {a b : InnerNetwork Site Level} (h : a.Mates b) : b.Mates a :=
  ⟨h.1.symm, h.2.symm⟩

/-- Every inner gateway has an IPsec tunnel set up with every inner gateway of the same level at
another site. -/
def SameLevelTunnels (configs : Array Configuration) (nets : List (InnerNetwork Site Level)) : Prop :=
  ∀ a ∈ nets, ∀ b ∈ nets, a.Mates b → TunnelSetup configs a.gateway b.gateway

instance [DecidableEq Site] [DecidableEq Level] (configs : Array Configuration)
    (nets : List (InnerNetwork Site Level)) : Decidable (SameLevelTunnels configs nets) :=
  inferInstanceAs (Decidable (∀ a ∈ nets, ∀ b ∈ nets, _))

/-- Every site has an inner network at every level that some site has. Then `SameLevelTunnels`
gives each inner gateway a tunnel to each other site (`SameLevelTunnels.exists_peer`). -/
def LevelsEverywhere (nets : List (InnerNetwork Site Level)) : Prop :=
  ∀ a ∈ nets, ∀ b ∈ nets, ∃ c ∈ nets, c.site = b.site ∧ c.level = a.level

instance [DecidableEq Site] [DecidableEq Level] (nets : List (InnerNetwork Site Level)) :
    Decidable (LevelsEverywhere nets) :=
  inferInstanceAs (Decidable (∀ a ∈ nets, ∀ b ∈ nets, ∃ c ∈ nets, _))

theorem SameLevelTunnels.exists_peer {configs : Array Configuration}
    {nets : List (InnerNetwork Site Level)} (h : SameLevelTunnels configs nets)
    (hl : LevelsEverywhere nets) {a b : InnerNetwork Site Level} (ha : a ∈ nets) (hb : b ∈ nets)
    (hab : a.site ≠ b.site) :
    ∃ c ∈ nets, c.site = b.site ∧ c.level = a.level ∧ TunnelSetup configs a.gateway c.gateway := by
  obtain ⟨c, hc, hs, hlc⟩ := hl a ha b hb
  exact ⟨c, hc, hs, hlc, h a ha c hc ⟨hs ▸ hab, hlc.symm⟩⟩

/-! ## The topology's edges -/

/-- Peer `i` of `ic` starts sessions with peer `r` of `rc`: its destination is the other's
address, and the two are of the same kind (route-based or crypto map). -/
theorem mem_topology {configs : Array Configuration} {ic rc : Configuration} {n m : String}
    {i r : IpsecPeerConfig} {policy : Option String} (hic : ic ∈ configs) (hrc : rc ∈ configs)
    (hi : (n, i) ∈ ic.ipsecPeerConfigs) (hr : (m, r) ∈ rc.ipsecPeerConfigs)
    (hkind : i.kind = .static (some r.localAddress) policy)
    (hne : (⟨rc.hostname, m⟩ : PeerId) ≠ ⟨ic.hostname, n⟩)
    (htype : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    { initiator := ⟨ic.hostname, n⟩, responder := ⟨rc.hostname, m⟩,
      session := session ic rc i r : Edge } ∈ topology configs := by
  have mem {c : Configuration} {n : String} {p : IpsecPeerConfig} (hc : c ∈ configs)
      (hp : (n, p) ∈ c.ipsecPeerConfigs) : (⟨c.hostname, n⟩, c, p) ∈ peers configs :=
    Array.mem_flatMap.mpr ⟨c, hc, Array.mem_map.mpr ⟨(n, p), hp, rfl⟩⟩
  refine Array.mem_flatMap.mpr ⟨_, mem hic hi, ?_⟩
  simp only [hkind]
  refine Array.mem_map.mpr ⟨_, Array.mem_filter.mpr ⟨mem hrc hr, ?_⟩, rfl⟩
  simp [hne, htype]

/-! ## Negotiation -/

/-- The IKE policy a static peer configuration uses toward `remote`, if that is its
destination. -/
def _root_.LeanBatfish.IpsecPeerConfig.policyToward? (p : IpsecPeerConfig) (remote : Ip) : Option String :=
  match p.kind with
  | .static dst policy => if dst = some remote then policy else none
  | .dynamic _ => none

/-- One side of a session, as its peer sees it: the policies `c` gives peer `p` at address
`remote` are found; they include the IKE proposal `ike`, the key `key`, the group `pfs` and the
IPsec proposal `esp`; and every IPsec proposal they include encrypts. -/
structure Offers (c : Configuration) (p : IpsecPeerConfig) (remote : Ip) (ike : IkePhase1Proposal)
    (key : String) (pfs : String) (esp : IpsecPhase2Proposal) : Prop where
  /-- Phase 1, toward the peer. -/
  phase1 : ∃ name ∈ p.policyToward? remote, ∃ policy ∈ c.ikePhase1Policies.find? name,
    (∃ k ∈ policy.ikePhase1Key, k.keyType = "PRE_SHARED_KEY_UNENCRYPTED" ∧ k.keyHash = some key) ∧
    ∃ n ∈ policy.ikePhase1Proposals, c.ikePhase1Proposals.find? n = some ike
  /-- Phase 2. -/
  phase2 : ∃ name ∈ p.ipsecPolicy, ∃ policy ∈ c.ipsecPhase2Policies.find? name,
    pfs ∈ policy.pfsKeyGroups ∧ (∃ n ∈ policy.proposals, c.ipsecPhase2Proposals.find? n = some esp) ∧
    ∀ n ∈ policy.proposals, ∀ q ∈ c.ipsecPhase2Proposals.find? n, q.encrypts = true

instance (c : Configuration) (p : IpsecPeerConfig) (remote : Ip) (ike : IkePhase1Proposal)
    (key pfs : String) (esp : IpsecPhase2Proposal) : Decidable (Offers c p remote ike key pfs esp) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem kind_of_policyToward {p : IpsecPeerConfig} {remote : Ip} {name : String}
    (h : name ∈ p.policyToward? remote) : p.kind = .static (some remote) (some name) := by
  unfold IpsecPeerConfig.policyToward? at h
  split at h
  · rename_i hk
    split at h
    · rename_i hd
      rw [hk, hd, Option.mem_def.mp h]
    · simp at h
  · simp at h

/-- Two sides that offer the same algorithms and key establish a session that encrypts. -/
theorem protects_of_offers {ic rc : Configuration} {i r : IpsecPeerConfig} {ri rr : Ip}
    {ike : IkePhase1Proposal} {key pfs : String} {esp : IpsecPhase2Proposal}
    (hi : Offers ic i ri ike key pfs esp) (hr : Offers rc r rr ike key pfs esp) :
    (session ic rc i r).protects = true := by
  obtain ⟨⟨iN, hik, iP, hiP, ⟨iK, hiK, hiT, hiH⟩, iPn, hiPn, hiPr⟩,
    iN2, hi2, iP2, hiP2, hiG, ⟨iEn, hiEn, hiE⟩, hiEnc⟩ := hi
  obtain ⟨⟨rN, hrk, rP, hrP, ⟨rK, hrK, hrT, hrH⟩, rPn, hrPn, hrPr⟩,
    rN2, hr2, rP2, hrP2, hrG, ⟨rEn, hrEn, hrE⟩, _⟩ := hr
  have hik := kind_of_policyToward hik
  have hrk := kind_of_policyToward hrk
  simp only [Option.mem_def] at hiP hiK hi2 hiP2 hrP hrK hr2 hrP2
  -- Both have the IKE proposal `ike`, so a compatible pair is found.
  have h1 : ∃ x, matchingIkeProposal ic rc iP.ikePhase1Proposals rP.ikePhase1Proposals = some x := by
    rw [← Option.isSome_iff_exists, matchingIkeProposal, Array.find?_isSome]
    refine ⟨ike, Array.mem_filterMap.mpr ⟨iPn, hiPn, hiPr⟩, Array.any_eq_true'.mpr
      ⟨ike, Array.mem_filterMap.mpr ⟨rPn, hrPn, hrPr⟩, ?_⟩⟩
    simp [ikeCompatible]
  -- Likewise for the IPsec proposal; whichever is chosen is the initiator's, and encrypts.
  have h2 : ∃ x, matchingIpsecProposal ic rc iP2.proposals rP2.proposals = some x ∧
      x.encrypts = true := by
    have hs : (matchingIpsecProposal ic rc iP2.proposals rP2.proposals).isSome := by
      rw [matchingIpsecProposal, Array.find?_isSome]
      refine ⟨esp, Array.mem_filterMap.mpr ⟨iEn, hiEn, hiE⟩, ?_⟩
      simpa using ⟨rEn, hrEn, hrE⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨x, hx, ?_⟩
    obtain ⟨n, hn, hq⟩ := Array.mem_filterMap.mp (Array.mem_of_find?_eq_some hx)
    exact hiEnc n hn x hq
  obtain ⟨x, h1⟩ := h1
  obtain ⟨y, h2, hy⟩ := h2
  have hs : session ic rc i r = { ikeProposal := some x, keyMatches := true, ipsecProposal := some y } := by
    simp [session, responderPolicy, Id.run, hik, hrk, hiP, hrP, h1, hiK, hrK, keysMatch, hiT, hrT,
      hiH, hrH, hi2, hr2, hiP2, hrP2, h2]
    -- They share the group `pfs`.
    obtain ⟨n, hn, rfl⟩ := Array.mem_iff_getElem.mp hiG
    exact ite_eq_right fun h => h n hn hrG
  simp [hs, Session.protects, Session.established, hy]

/-! ## Any number of sites, levels and inner networks -/

/-- What the inner gateways agree on: the address of each, the pre-shared key of each pair
(Batfish keeps its hash), and the algorithms. -/
structure Plan (Site Level : Type) where
  address : InnerNetwork Site Level → Ip
  key : InnerNetwork Site Level → InnerNetwork Site Level → String
  ike : IkePhase1Proposal
  /-- The group for perfect forward secrecy. -/
  pfs : String
  esp : IpsecPhase2Proposal

/-- The plan makes sense for the inner networks `nets`: where a tunnel is needed, the two
gateways are different devices and have one key for each other. -/
def Plan.Agreed (P : Plan Site Level) (nets : List (InnerNetwork Site Level)) : Prop :=
  ∀ a ∈ nets, ∀ b ∈ nets, a.Mates b → a.gateway ≠ b.gateway ∧ P.key a b = P.key b a

/-- Configuration `c`, of the inner gateway of `a`, follows the plan toward the inner network
`b`: it has a tunnel interface with a peer configuration from `a`'s address to `b`'s, that
offers the plan's algorithms and the pair's key. -/
def Plan.Toward (P : Plan Site Level) (c : Configuration) (a b : InnerNetwork Site Level) : Prop :=
  ∃ np ∈ c.ipsecPeerConfigs, np.2.localAddress = P.address a ∧ np.2.tunnelInterface.isSome = true ∧
    Offers c np.2 (P.address b) P.ike (P.key a b) P.pfs P.esp

/-- The inner gateway of `a` follows the plan: toward every inner network of the same level at
another site. This only looks at one device's configuration. -/
def Plan.Follows (P : Plan Site Level) (nets : List (InnerNetwork Site Level)) (c : Configuration)
    (a : InnerNetwork Site Level) : Prop :=
  c.hostname = a.gateway ∧ ∀ b ∈ nets, a.Mates b → P.Toward c a b

instance (P : Plan Site Level) (c : Configuration) (a b : InnerNetwork Site Level) :
    Decidable (P.Toward c a b) := inferInstanceAs (Decidable (∃ np ∈ c.ipsecPeerConfigs, _))

instance [DecidableEq Site] [DecidableEq Level] (P : Plan Site Level)
    (nets : List (InnerNetwork Site Level)) (c : Configuration) (a : InnerNetwork Site Level) :
    Decidable (P.Follows nets c a) :=
  inferInstanceAs (Decidable (_ ∧ ∀ b ∈ nets, _))

instance [DecidableEq Site] [DecidableEq Level] (P : Plan Site Level)
    (nets : List (InnerNetwork Site Level)) : Decidable (P.Agreed nets) :=
  inferInstanceAs (Decidable (∀ a ∈ nets, ∀ b ∈ nets, _))

/-- **Same-level tunnels, for any inner networks.** If each inner gateway follows the plan, then every inner gateway has a tunnel set up with every inner gateway
of the same level at another site — however many sites, levels and inner networks there are,
and whatever other devices the network has. -/
theorem sameLevelTunnels_of_follows (P : Plan Site Level) {configs : Array Configuration}
    {nets : List (InnerNetwork Site Level)}
    (hP : P.Agreed nets)
    (hfollow : ∀ a ∈ nets, ∃ c ∈ configs, P.Follows nets c a) : SameLevelTunnels configs nets := by
  intro a ha b hb hab
  obtain ⟨c, hc, hca, hcm⟩ := hfollow a ha
  obtain ⟨d, hd, hdb, hdm⟩ := hfollow b hb
  obtain ⟨⟨n, p⟩, hp, hpl, hpt, hpo⟩ := hcm b hb hab
  obtain ⟨⟨m, q⟩, hq, hql, hqt, hqo⟩ := hdm a ha hab.symm
  obtain ⟨hgw, hkey⟩ := hP a ha b hb hab
  rw [← hkey] at hqo
  have hne : c.hostname ≠ d.hostname := by rw [hca, hdb]; exact hgw
  obtain ⟨pN, hpk, _⟩ := hpo.phase1
  obtain ⟨qN, hqk, _⟩ := hqo.phase1
  have hpk := kind_of_policyToward hpk
  have hqk := kind_of_policyToward hqk
  simp only at hpl hql hpt hqt hpk hqk hpo hqo
  exact ⟨_, mem_topology hc hd hp hq (hql ▸ hpk) (fun h => hne (congrArg PeerId.host h).symm)
      (hpt.trans hqt.symm),
    _, mem_topology hd hc hq hp (hpl ▸ hqk) (fun h => hne (congrArg PeerId.host h))
      (hqt.trans hpt.symm),
    hca, hdb, rfl, rfl, protects_of_offers hpo hqo, protects_of_offers hqo hpo⟩

end LeanBatfish.Ipsec
