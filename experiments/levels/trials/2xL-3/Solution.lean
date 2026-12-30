import spec.Model

namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem mem_topology {C : Array Configuration} {ic rc : Configuration} {n m : String}
    {i r : IpsecPeerConfig} {dst : Ip} {pol : Option String}
    (hic : ic ∈ C) (hi : (n, i) ∈ ic.ipsecPeerConfigs)
    (hrc : rc ∈ C) (hr : (m, r) ∈ rc.ipsecPeerConfigs)
    (hk : i.kind = .static (some dst) pol) (hd : r.localAddress = dst)
    (hne : (⟨rc.hostname, m⟩ : PeerId) ≠ ⟨ic.hostname, n⟩)
    (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    ∃ e ∈ topology C, e.initiator = ⟨ic.hostname, n⟩ ∧ e.responder = ⟨rc.hostname, m⟩ ∧
      e.session = session ic rc i r := by
  refine ⟨{ initiator := ⟨ic.hostname, n⟩, responder := ⟨rc.hostname, m⟩,
            session := session ic rc i r }, ?_, rfl, rfl, rfl⟩
  have hp : ∀ {c : Configuration} {k : String} {p : IpsecPeerConfig}, c ∈ C →
      (k, p) ∈ c.ipsecPeerConfigs → ((⟨c.hostname, k⟩ : PeerId), c, p) ∈ peers C := by
    intro c k p hc hkp
    simp only [peers, Array.mem_flatMap, Array.mem_map]
    exact ⟨c, hc, (k, p), hkp, rfl⟩
  simp only [topology, Array.mem_flatMap]
  refine ⟨_, hp hic hi, ?_⟩
  simp only [hk, Array.mem_map, Array.mem_filter]
  refine ⟨_, ⟨hp hrc hr, ?_⟩, rfl⟩
  simp [hd, ht, hne]

end Company
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem other12 : otherSites 2 1 = [2] := by decide
theorem other21 : otherSites 2 2 = [1] := by decide

theorem inner_peers (s t l : Nat) (h : otherSites 2 s = [t]) :
    (innerGateway 2 s l).ipsecPeerConfigs =
      #[(s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t
          { hostname := innerName t l, address := innerAddress t l
            key := s!"level{l}-{min s t}-{max s t}" })] := by
  simp [innerGateway, gateway, h]

theorem inner_session (s t l : Nat) (hs : otherSites 2 s = [t]) (ht : otherSites 2 t = [s]) :
    (session (innerGateway 2 s l) (innerGateway 2 t l)
      (tunnel innerProfile (innerAddress s l) t
          { hostname := innerName t l, address := innerAddress t l
            key := s!"level{l}-{min s t}-{max s t}" })
      (tunnel innerProfile (innerAddress t l) s
          { hostname := innerName s l, address := innerAddress s l
            key := s!"level{l}-{min t s}-{max t s}" })).protects = true := by
  simp [session, innerGateway, gateway, hs, ht, tunnel, NameMap.find?, responderPolicy,
    ikePolicy, matchingIkeProposal, matchingIpsecProposal, preSharedKey, keysMatch,
    Session.protects, Session.established, Nat.min_comm, Nat.max_comm, ikeCompatible, innerProfile,
    IpsecPhase2Proposal.encrypts]
end Company

namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem inner_mem (levels s l : Nat) (hs : s ∈ numbers 2) (hl : l ∈ numbers levels) :
    innerGateway 2 s l ∈ configs 2 levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

theorem inner_hostname (s l : Nat) : (innerGateway 2 s l).hostname = innerName s l := rfl

theorem inner_tunnel (levels s t l : Nat) (hs : s ∈ numbers 2) (htm : t ∈ numbers 2)
    (hl : l ∈ numbers levels)
    (hst : otherSites 2 s = [t]) (hts : otherSites 2 t = [s])
    (hne : s!"Tunnel{s}" ≠ s!"Tunnel{t}") :
    TunnelSetup (configs 2 levels) (innerName s l) (innerName t l) := by
  have mi : ∀ {x y}, otherSites 2 x = [y] → (s!"Tunnel{y}", tunnel innerProfile (innerAddress x l) y
          { hostname := innerName y l, address := innerAddress y l
            key := s!"level{l}-{min x y}-{max x y}" }) ∈ (innerGateway 2 x l).ipsecPeerConfigs :=
    fun h => by rw [inner_peers _ _ _ h]; simp
  obtain ⟨e, he, e1, e2, e3⟩ := mem_topology (inner_mem levels s l hs hl) (mi hst)
    (inner_mem levels t l htm hl) (mi hts) rfl rfl
    (fun h => hne (congrArg PeerId.name h)) rfl
  obtain ⟨f, hf, f1, f2, f3⟩ := mem_topology (inner_mem levels t l htm hl) (mi hts)
    (inner_mem levels s l hs hl) (mi hst) rfl rfl
    (fun h => hne (congrArg PeerId.name h).symm) rfl
  refine ⟨e, he, f, hf, by rw [e1]; rfl, by rw [e2]; rfl, by rw [f1, e2], by rw [f2, e1], ?_, ?_⟩
  · rw [e3]; exact inner_session s t l hst hts
  · rw [f3]; exact inner_session t s l hts hst

theorem same_level_tunnels (levels : Nat) :
    SameLevelTunnels (configs 2 levels) (innerNetworks 2 levels) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have h2 : numbers 2 = [1, 2] := rfl
  have m1 : 1 ∈ numbers 2 := by decide
  have m2 : 2 ∈ numbers 2 := by decide
  rw [h2] at hs
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl
  · refine ⟨{ gateway := innerName 2 l, site := 2, level := l }, ?_, by simp, rfl, ?_⟩
    · simp only [innerNetworks, List.mem_flatMap, List.mem_map]; exact ⟨2, m2, l, hl, rfl⟩
    · exact inner_tunnel levels 1 2 l m1 m2 hl other12 other21 (by decide)
  · refine ⟨{ gateway := innerName 1 l, site := 1, level := l }, ?_, by simp, rfl, ?_⟩
    · simp only [innerNetworks, List.mem_flatMap, List.mem_map]; exact ⟨1, m1, l, hl, rfl⟩
    · exact inner_tunnel levels 2 1 l m2 m1 hl other21 other12 (by decide)

end Company
