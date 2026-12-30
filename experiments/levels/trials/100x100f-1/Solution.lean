import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers configs := by
  unfold peers
  rw [Array.mem_flatMap]
  exact ⟨c, hc, Array.mem_map.2 ⟨_, hp, rfl⟩⟩

theorem mem_topology {configs : Array Configuration}
    {iId rId : PeerId} {ic rc : Configuration} {i r : IpsecPeerConfig} {dst : Ip}
    {pol : Option String}
    (hi : (iId, ic, i) ∈ peers configs) (hr : (rId, rc, r) ∈ peers configs)
    (hk : i.kind = .static (some dst) pol)
    (hcond : (r.localAddress == dst && rId != iId &&
      i.tunnelInterface.isSome == r.tunnelInterface.isSome) = true) :
    ({ initiator := iId, responder := rId, session := session ic rc i r } : Edge)
      ∈ topology configs := by
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨(iId, ic, i), hi, ?_⟩
  simp only [hk]
  exact Array.mem_map.2 ⟨(rId, rc, r), Array.mem_filter.2 ⟨hr, hcond⟩, rfl⟩

/-- The other site chosen as the partner of site `s`. -/
def partner (s : Nat) : Nat := if s = 1 then 2 else 1

def innerPeer (s l t : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

def innerTunnel (s l t : Nat) : IpsecPeerConfig :=
  tunnel innerProfile (innerAddress s l) t (innerPeer s l t)

def okOne (s l t : Nat) : Bool :=
  (session (innerGateway 100 s l) (innerGateway 100 t l) (innerTunnel s l t)
      (innerTunnel t l s)).protects &&
  ((innerTunnel t l s).localAddress == innerAddress t l &&
    (({ host := innerName t l, name := s!"Tunnel{s}" } : PeerId) !=
      { host := innerName s l, name := s!"Tunnel{t}" }) &&
    (innerTunnel s l t).tunnelInterface.isSome == (innerTunnel t l s).tunnelInterface.isSome)

def ok (s l : Nat) : Bool := okOne s l (partner s) && okOne (partner s) l s

theorem all_ok : ∀ s, s < 100 → ∀ l, l < 100 → ok (s + 1) (l + 1) = true := by
  native_decide

theorem mem_numbers {n x : Nat} : x ∈ numbers n ↔ 1 ≤ x ∧ x ≤ n := by
  unfold numbers
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem gateway_mem {s l : Nat} (hs : s ∈ numbers 100) (hl : l ∈ numbers 100) :
    innerGateway 100 s l ∈ configs 100 100 := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)⟩

theorem tunnel_mem {s l t : Nat} (ht : t ∈ otherSites 100 s) :
    (s!"Tunnel{t}", innerTunnel s l t) ∈ (innerGateway 100 s l).ipsecPeerConfigs := by
  simp only [innerGateway, gateway, List.mem_toArray, List.map_map]
  exact List.mem_map.2 ⟨t, ht, rfl⟩

theorem peer_mem {s l t : Nat} (hs : s ∈ numbers 100) (hl : l ∈ numbers 100)
    (ht : t ∈ otherSites 100 s) :
    (({ host := innerName s l, name := s!"Tunnel{t}" } : PeerId), innerGateway 100 s l,
      innerTunnel s l t) ∈ peers (configs 100 100) :=
  mem_peers (gateway_mem hs hl) (tunnel_mem ht)

theorem setup {s l t : Nat} (hs : s ∈ numbers 100) (hl : l ∈ numbers 100)
    (ht : t ∈ numbers 100) (hst : t ≠ s) (h1 : okOne s l t = true) (h2 : okOne t l s = true) :
    TunnelSetup (configs 100 100) (innerName s l) (innerName t l) := by
  have hts : t ∈ otherSites 100 s := List.mem_filter.2 ⟨ht, by simpa using hst⟩
  have hsts : s ∈ otherSites 100 t := List.mem_filter.2 ⟨hs, by simpa using Ne.symm hst⟩
  simp only [okOne, Bool.and_eq_true] at h1 h2
  exact ⟨_, mem_topology (peer_mem hs hl hts) (peer_mem ht hl hsts) rfl
      (by simpa [Bool.and_eq_true, innerPeer] using h1.2),
    _, mem_topology (peer_mem ht hl hsts) (peer_mem hs hl hts) rfl
      (by simpa [Bool.and_eq_true, innerPeer] using h2.2),
    rfl, rfl, rfl, rfl, h1.1, h2.1⟩

theorem same_level_tunnels :
    SameLevelTunnels (configs 100 100) (innerNetworks 100 100) := by
  intro a ha
  unfold innerNetworks at ha
  simp only [List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have hs' := mem_numbers.1 hs
  have hl' := mem_numbers.1 hl
  have hok := all_ok (s - 1) (by omega) (l - 1) (by omega)
  rw [show s - 1 + 1 = s by omega, show l - 1 + 1 = l by omega] at hok
  simp only [ok, Bool.and_eq_true] at hok
  have hp : partner s ∈ numbers 100 := mem_numbers.2 (by unfold partner; split <;> omega)
  have hne : partner s ≠ s := by unfold partner; split <;> omega
  refine ⟨{ gateway := innerName (partner s) l, site := partner s, level := l }, ?_, hne, rfl,
    setup hs hl hp hne hok.1 hok.2⟩
  unfold innerNetworks
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨partner s, hp, l, hl, rfl⟩

end Company
