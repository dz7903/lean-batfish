import spec.Model
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem toString_inj {s t : Nat} (h : toString s = toString t) : s = t := by
  have h' : Nat.toDigits 10 s = Nat.toDigits 10 t := by
    have := congrArg String.toList h
    simpa [Nat.toString_eq_repr, Nat.toList_repr] using this
  rw [← Nat.ofDigitChars_ten_toDigits (n := s), h', Nat.ofDigitChars_ten_toDigits]

theorem innerName_inj {s t : Nat} (h : innerName s 1 = innerName t 1) : s = t := by
  apply toString_inj
  simp [innerName] at h
  exact h

def peerOf (s t : Nat) : Peer :=
  { hostname := innerName t 1, address := innerAddress t 1, key := s!"level1-{min s t}-{max s t}" }

theorem innerGateway_eq (sites s : Nat) : innerGateway sites s 1 =
    gateway (innerName s 1) (innerAddress s 1) innerProfile
      ((otherSites sites s).map fun t => (t, peerOf s t)) := rfl

theorem find?_policy (s t : Nat) (L : List Nat) (ht : t ∈ L) :
    NameMap.find? ((L.map fun t => (t, peerOf s t)).map
      (fun (x : Nat × Peer) => ("TO-" ++ x.2.hostname, ikePolicy x.2))).toArray
      ("TO-" ++ innerName t 1) = some (ikePolicy (peerOf s t)) := by
  induction L with
  | nil => simp at ht
  | cons u L ih =>
    unfold NameMap.find?
    by_cases hu : u = t
    · subst hu; simp [peerOf]
    · have : t ∈ L := by simp at ht; rcases ht with h | h; exact absurd h.symm hu; exact h
      have ih := ih this
      unfold NameMap.find? at ih
      have hne : ("TO-" ++ innerName u 1 == "TO-" ++ innerName t 1) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq, String.append_right_inj]
        exact fun h => hu (innerName_inj h)
      simpa [peerOf, hne] using ih

def tun (s t : Nat) : IpsecPeerConfig := tunnel innerProfile (innerAddress s 1) t (peerOf s t)

theorem keys_match (s t : Nat) :
    keysMatch (preSharedKey (peerOf s t)) (preSharedKey (peerOf t s)) = true := by
  simp [keysMatch, preSharedKey, peerOf, Nat.min_comm s t, Nat.max_comm s t]

theorem matching_ike (ic rc : Configuration)
    (h3 : ic.ikePhase1Proposals = #[(ike.name, ike)]) (h4 : rc.ikePhase1Proposals = #[(ike.name, ike)]) :
    matchingIkeProposal ic rc #[ike.name] #[ike.name] = some ike := by
  simp [matchingIkeProposal, h3, h4, NameMap.find?, ike, ikeCompatible]

theorem matching_ipsec (ic rc : Configuration)
    (h7 : ic.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)])
    (h8 : rc.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)]) :
    matchingIpsecProposal ic rc #[innerProfile.transformSet] #[innerProfile.transformSet] =
      some innerProfile.esp := by
  simp [matchingIpsecProposal, h7, h8, NameMap.find?]

theorem session_generic (ic rc : Configuration) (s t : Nat)
    (h1 : ic.ikePhase1Policies.find? ("TO-" ++ innerName t 1) = some (ikePolicy (peerOf s t)))
    (h2 : rc.ikePhase1Policies.find? ("TO-" ++ innerName s 1) = some (ikePolicy (peerOf t s)))
    (h3 : ic.ikePhase1Proposals = #[(ike.name, ike)]) (h4 : rc.ikePhase1Proposals = #[(ike.name, ike)])
    (h5 : ic.ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })])
    (h6 : rc.ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })])
    (h7 : ic.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)])
    (h8 : rc.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)]) :
    (session ic rc (tun s t) (tun t s)).protects = true := by
  have e1 : (peerOf s t).hostname = innerName t 1 := rfl
  have e2 : (peerOf t s).hostname = innerName s 1 := rfl
  have hk := keys_match s t
  have hi := matching_ike ic rc h3 h4
  have hp := matching_ipsec ic rc h7 h8
  simp only [session, tun, tunnel, responderPolicy, Option.bind_some, h1, h2, e1, e2, ikePolicy, hi,
    Option.isSome_some, hk, Bool.true_and, Bool.not_true, Id.run, h5, h6]
  simp only [innerProfile] at hp
  simp [hp, NameMap.find?, Session.protects, Session.established, IpsecPhase2Proposal.encrypts, innerProfile]
  simp [pure]

theorem peer_mem (sites s t : Nat) (hs : s ∈ numbers sites) (hst : t ∈ otherSites sites s) :
    (({ host := innerName s 1, name := s!"Tunnel{t}" } : PeerId), innerGateway sites s 1, tun s t) ∈
      peers (configs sites 1) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨innerGateway sites s 1, ?_, ?_⟩
  · simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons]
    exact ⟨s, hs, Or.inr (List.mem_map.mpr ⟨1, by simp [numbers], rfl⟩)⟩
  · simp only [innerGateway_eq, gateway, List.map_toArray, List.mem_toArray, List.map_map,
      List.mem_map]
    exact ⟨t, hst, rfl⟩

def edge (sites s t : Nat) : Edge :=
  { initiator := { host := innerName s 1, name := s!"Tunnel{t}" }
    responder := { host := innerName t 1, name := s!"Tunnel{s}" }
    session := session (innerGateway sites s 1) (innerGateway sites t 1) (tun s t) (tun t s) }

theorem edge_mem (sites s t : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : t ∈ otherSites sites s) (hts : s ∈ otherSites sites t) :
    edge sites s t ∈ topology (configs sites 1) := by
  have hne : s ≠ t := by
    intro h; subst h; simp [otherSites] at hst
  unfold topology
  simp only []
  rw [Array.mem_flatMap]
  refine ⟨_, peer_mem sites s t hs hst, ?_⟩
  simp only [tun, tunnel]
  rw [Array.mem_map]
  refine ⟨((⟨innerName t 1, s!"Tunnel{s}"⟩ : PeerId), innerGateway sites t 1, tun t s), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨peer_mem sites t s ht hts, ?_⟩
  have hn : innerName t 1 ≠ innerName s 1 := fun h => hne (innerName_inj h).symm
  simp [tun, tunnel, peerOf, hn]

theorem edge_protects (sites s t : Nat) (hst : t ∈ otherSites sites s)
    (hts : s ∈ otherSites sites t) : (edge sites s t).session.protects = true :=
  session_generic _ _ s t (find?_policy s t _ hst) (find?_policy t s _ hts) rfl rfl rfl rfl rfl rfl

theorem tunnel_setup (sites s t : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hne : s ≠ t) : TunnelSetup (configs sites 1) (innerName s 1) (innerName t 1) := by
  have hst : t ∈ otherSites sites s := by simp [otherSites, ht]; exact fun h => hne h.symm
  have hts : s ∈ otherSites sites t := by simp [otherSites, hs]; exact hne
  exact ⟨edge sites s t, edge_mem sites s t hs ht hst hts, edge sites t s, edge_mem sites t s ht hs hts hst,
    rfl, rfl, rfl, rfl, edge_protects sites s t hst hts, edge_protects sites t s hts hst⟩

theorem same_level_tunnels (sites : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites 1) (innerNetworks sites 1) := by
  intro a ha
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩ := ha
  have hl0 : l = 0 := by omega
  subst hl0
  let t := if s = 0 then 2 else 1
  have ht : t - 1 < sites := by simp only [t]; split <;> omega
  have hne : s + 1 ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t 1, site := t, level := 1 }, ?_, hne.symm, rfl, ?_⟩
  · simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨t, ⟨t - 1, ht, by simp only [t]; split <;> omega⟩, 1, ⟨0, by omega, rfl⟩, rfl⟩
  · apply tunnel_setup sites (s + 1) t
    · exact List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
    · exact List.mem_map.mpr ⟨t - 1, List.mem_range.mpr ht, by simp only [t]; split <;> omega⟩
    · exact hne
