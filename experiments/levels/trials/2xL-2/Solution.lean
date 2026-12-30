import spec.Model
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem session_protects (h1 h2 : String) (a1 a2 : Ip) (pr : Profile) (n m : Nat) (p q : Peer)
    (hp : p.hostname = h2) (hq : q.hostname = h1) (hk : p.key = q.key) (henc : pr.esp.encrypts = true) :
    (session (gateway h1 a1 pr [(n, p)]) (gateway h2 a2 pr [(m, q)])
      (tunnel pr a1 n p) (tunnel pr a2 m q)).protects = true := by
  subst hp hq
  simp [session, gateway, tunnel, responderPolicy, NameMap.find?, ikePolicy, preSharedKey,
    matchingIkeProposal, matchingIpsecProposal, keysMatch, ike, ikeCompatible, Session.protects,
    Session.established, hk, henc]
  
end Company
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem mem_topology (cfgs : Array Configuration) (h1 h2 : String) (a1 a2 : Ip) (pr : Profile)
    (n m : Nat) (p q : Peer)
    (hg1 : gateway h1 a1 pr [(n, p)] ∈ cfgs) (hg2 : gateway h2 a2 pr [(m, q)] ∈ cfgs)
    (hpa : p.address = a2) (hne : n.repr ≠ m.repr) :
    ({ initiator := ⟨h1, s!"Tunnel{n}"⟩, responder := ⟨h2, s!"Tunnel{m}"⟩,
       session := session (gateway h1 a1 pr [(n, p)]) (gateway h2 a2 pr [(m, q)])
         (tunnel pr a1 n p) (tunnel pr a2 m q) } : Edge) ∈ topology cfgs := by
  unfold topology
  rw [Array.mem_flatMap]
  refine ⟨(⟨h1, s!"Tunnel{n}"⟩, gateway h1 a1 pr [(n, p)], tunnel pr a1 n p), ?_, ?_⟩
  · simp only [peers, Array.mem_flatMap]
    exact ⟨_, hg1, by simp [gateway]⟩
  · simp only [tunnel]
    simp only [Array.mem_map, Array.mem_filter]
    refine ⟨(⟨h2, s!"Tunnel{m}"⟩, gateway h2 a2 pr [(m, q)], tunnel pr a2 m q), ⟨?_, ?_⟩, rfl⟩
    · simp only [peers, Array.mem_flatMap]
      exact ⟨_, hg2, by simp [gateway]⟩
    · simp [tunnel, hpa]; intro _ h; exact hne h.symm
end Company
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem inner_setup (cfgs : Array Configuration) (s t l : Nat)
    (hs : innerGateway 2 s l ∈ cfgs) (ht : innerGateway 2 t l ∈ cfgs)
    (hst : otherSites 2 s = [t]) (hts : otherSites 2 t = [s]) (hne : t.repr ≠ s.repr)
    (hmin : min s t = min t s) (hmax : max s t = max t s) :
    TunnelSetup cfgs (innerName s l) (innerName t l) := by
  simp only [innerGateway, hst, hts, List.map_cons, List.map_nil] at hs ht
  refine ⟨_, mem_topology cfgs _ _ _ _ _ _ _ _ _ hs ht rfl hne,
          _, mem_topology cfgs _ _ _ _ _ _ _ _ _ ht hs rfl (Ne.symm hne),
          rfl, rfl, rfl, rfl, ?_, ?_⟩
  · exact session_protects _ _ _ _ _ _ _ _ _ rfl rfl (by simp [hmin, hmax]) (by simp [innerProfile, IpsecPhase2Proposal.encrypts])
  · exact session_protects _ _ _ _ _ _ _ _ _ rfl rfl (by simp [hmin, hmax]) (by simp [innerProfile, IpsecPhase2Proposal.encrypts])

theorem same_level_tunnels (levels : Nat) :
    SameLevelTunnels (configs 2 levels) (innerNetworks 2 levels) := by
  intro a ha
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range] at ha
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩ := ha
  have mem : ∀ s, s < 2 → innerGateway 2 (s+1) (l+1) ∈ configs 2 levels := by
    intro s hs
    simp only [configs, numbers, List.mem_toArray, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.mem_range]
    exact ⟨s+1, ⟨s, hs, rfl⟩, Or.inr ⟨l+1, ⟨l, hl, rfl⟩, rfl⟩⟩
  have netmem : ∀ s, s < 2 → ({ gateway := innerName (s+1) (l+1), site := s+1, level := l+1 } :
      InnerNetwork Nat Nat) ∈ innerNetworks 2 levels := by
    intro s hs
    simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨s+1, ⟨s, hs, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  match s, hs with
  | 0, _ =>
    exact ⟨_, netmem 1 (by decide), by simp, rfl,
      inner_setup _ 1 2 _ (mem 0 (by decide)) (mem 1 (by decide)) (by decide) (by decide)
        (by decide) rfl rfl⟩
  | 1, _ =>
    exact ⟨_, netmem 0 (by decide), by simp, rfl,
      inner_setup _ 2 1 _ (mem 1 (by decide)) (mem 0 (by decide)) (by decide) (by decide)
        (by decide) rfl rfl⟩
end Company
