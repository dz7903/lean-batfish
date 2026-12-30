import spec.Model
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem session_protects (prof : Profile) (hA hB : String) (aA aB : Ip) (kA kB : String) (m n : Nat)
    (hk : kA = kB) (henc : prof.esp.encrypts = true) :
    (session (gateway hA aA prof [(m, ⟨hB, aB, kA⟩)]) (gateway hB aB prof [(n, ⟨hA, aA, kB⟩)])
      (tunnel prof aA m ⟨hB, aB, kA⟩) (tunnel prof aB n ⟨hA, aA, kB⟩)).protects = true := by
  subst hk
  simp [session, gateway, tunnel, NameMap.find?, responderPolicy, ikePolicy, matchingIkeProposal,
    matchingIpsecProposal, ike, ikeCompatible, preSharedKey, keysMatch, Session.protects,
    Session.established, henc]
end Company
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers configs := by
  simp only [peers, Array.mem_flatMap, Array.mem_map]
  exact ⟨c, hc, (name, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {iId rId : PeerId} {ic rc : Configuration}
    {i r : IpsecPeerConfig} (hi : (iId, ic, i) ∈ peers configs) (hr : (rId, rc, r) ∈ peers configs)
    {dst : Ip} {pol : Option String} (hk : i.kind = .static (some dst) pol)
    (hd : r.localAddress = dst) (hne : rId ≠ iId)
    (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    ({ initiator := iId, responder := rId, session := session ic rc i r } : Edge) ∈ topology configs := by
  simp only [topology, Array.mem_flatMap]
  refine ⟨(iId, ic, i), hi, ?_⟩
  rw [hk]
  simp only [Array.mem_map, Array.mem_filter]
  exact ⟨(rId, rc, r), ⟨hr, by simp [hd, hne, ht]⟩, rfl⟩
end Company
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem tunnelSetup_pair {configs : Array Configuration} (prof : Profile) (hA hB : String)
    (aA aB : Ip) (kA kB : String) (m n : Nat) (hk : kA = kB) (henc : prof.esp.encrypts = true)
    (hmn : s!"Tunnel{m}" ≠ s!"Tunnel{n}")
    (hAm : gateway hA aA prof [(m, ⟨hB, aB, kA⟩)] ∈ configs)
    (hBm : gateway hB aB prof [(n, ⟨hA, aA, kB⟩)] ∈ configs) :
    TunnelSetup configs hA hB := by
  have pA := mem_peers (name := s!"Tunnel{m}") (p := tunnel prof aA m ⟨hB, aB, kA⟩) hAm
    (by simp [gateway])
  have pB := mem_peers (name := s!"Tunnel{n}") (p := tunnel prof aB n ⟨hA, aA, kB⟩) hBm
    (by simp [gateway])
  refine ⟨_, mem_topology pA pB rfl rfl ?_ rfl, _, mem_topology pB pA rfl rfl ?_ rfl,
    rfl, rfl, rfl, rfl, session_protects prof hA hB aA aB kA kB m n hk henc,
    session_protects prof hB hA aB aA kB kA n m hk.symm henc⟩
  · exact fun h => hmn (congrArg PeerId.name h).symm
  · exact fun h => hmn (congrArg PeerId.name h)

theorem same_level_tunnels (levels : Nat) :
    SameLevelTunnels (configs 2 levels) (innerNetworks 2 levels) := by
  intro a ha
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, ⟨s', hs', rfl⟩, l, ⟨l', hl', rfl⟩, rfl⟩ := ha
  have hl : l' + 1 ∈ numbers levels := by simp [numbers] at hl' ⊢; omega
  have mem : ∀ s, s ∈ numbers 2 → innerGateway 2 s (l' + 1) ∈ configs 2 levels := by
    intro s hs
    simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
    exact ⟨s, hs, Or.inr ⟨l' + 1, hl, rfl⟩⟩
  have henc : innerProfile.esp.encrypts = true := by
    simp [innerProfile, IpsecPhase2Proposal.encrypts]
  simp at hs'
  rcases (by omega : s' = 0 ∨ s' = 1) with rfl | rfl
  · refine ⟨{ gateway := innerName 2 (l' + 1), site := 2, level := l' + 1 }, ?_, by simp, rfl, ?_⟩
    · simp [innerNetworks, numbers] at hl' ⊢
      exact ⟨2, ⟨1, by decide, rfl⟩, l', hl', rfl, rfl, rfl⟩
    · exact tunnelSetup_pair innerProfile _ _ _ _ _ _ 2 1 (by simp) henc (by decide)
        (mem 1 (by decide)) (mem 2 (by decide))
  · refine ⟨{ gateway := innerName 1 (l' + 1), site := 1, level := l' + 1 }, ?_, by simp, rfl, ?_⟩
    · simp [innerNetworks, numbers] at hl' ⊢
      exact ⟨1, ⟨0, by decide, rfl⟩, l', hl', rfl, rfl, rfl⟩
    · exact tunnelSetup_pair innerProfile _ _ _ _ _ _ 1 2 (by simp) henc (by decide)
        (mem 2 (by decide)) (mem 1 (by decide))
end Company
