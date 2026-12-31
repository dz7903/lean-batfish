import LeanBatfish.Semantics.SecurityLevels

namespace LeanBatfish.Ipsec

/-- Local check: some peer configuration `i` of `c` and `r` of `d` form a tunnel set up both ways. -/
def pairOk (c d : Configuration) (ni : String) (i : IpsecPeerConfig) (nr : String) (r : IpsecPeerConfig) :
    Bool :=
  (match i.kind with
   | .static (some dst) _ =>
     r.localAddress == dst &&
       (({ host := d.hostname, name := nr } : PeerId) != { host := c.hostname, name := ni }) &&
       i.tunnelInterface.isSome == r.tunnelInterface.isSome
   | _ => false) &&
  (match r.kind with
   | .static (some dst) _ =>
     i.localAddress == dst &&
       (({ host := c.hostname, name := ni } : PeerId) != { host := d.hostname, name := nr }) &&
       r.tunnelInterface.isSome == i.tunnelInterface.isSome
   | _ => false) &&
  (session c d i r).protects && (session d c r i).protects

def checkPair (c d : Configuration) : Bool :=
  c.ipsecPeerConfigs.any fun (ni, i) => d.ipsecPeerConfigs.any fun (nr, r) => pairOk c d ni i nr r

theorem mem_peers {configs : Array Configuration} {c : Configuration} {n : String} {p : IpsecPeerConfig}
    (hc : c ∈ configs) (hp : (n, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name := n } : PeerId), c, p) ∈ peers configs := by
  unfold peers
  simp only [Array.mem_flatMap, Array.mem_map]
  exact ⟨c, hc, (n, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {c d : Configuration} {ni nr : String}
    {i r : IpsecPeerConfig} (hc : c ∈ configs) (hd : d ∈ configs)
    (hi : (ni, i) ∈ c.ipsecPeerConfigs) (hr : (nr, r) ∈ d.ipsecPeerConfigs)
    (dst : Ip) (pol : Option String) (hk : i.kind = .static (some dst) pol)
    (h : (r.localAddress == dst &&
       (({ host := d.hostname, name := nr } : PeerId) != { host := c.hostname, name := ni }) &&
       i.tunnelInterface.isSome == r.tunnelInterface.isSome) = true) :
    ({ initiator := { host := c.hostname, name := ni }, responder := { host := d.hostname, name := nr },
       session := session c d i r } : Edge) ∈ topology configs := by
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨_, mem_peers hc hi, ?_⟩
  simp only [hk, Array.mem_map, Array.mem_filter]
  exact ⟨_, ⟨mem_peers hd hr, h⟩, rfl⟩

theorem tunnelSetup_of_checkPair {configs : Array Configuration} {c d : Configuration}
    (hc : c ∈ configs) (hd : d ∈ configs) (h : checkPair c d = true) :
    TunnelSetup configs c.hostname d.hostname := by
  unfold checkPair at h
  simp only [Array.any_eq_true'] at h
  obtain ⟨⟨ni, i⟩, hi, ⟨nr, r⟩, hr, h⟩ := h
  unfold pairOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  split at h1
  case h_2 => exact absurd h1 Bool.false_ne_true
  rename_i dst pol hk
  split at h2
  case h_2 => exact absurd h2 Bool.false_ne_true
  rename_i dst' pol' hk'
  exact ⟨_, mem_topology hc hd hi hr dst pol hk h1,
    _, mem_topology hd hc hr hi dst' pol' hk' h2,
    rfl, rfl, rfl, rfl, h3, h4⟩

end LeanBatfish.Ipsec
