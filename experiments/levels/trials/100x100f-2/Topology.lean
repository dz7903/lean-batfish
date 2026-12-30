import LeanBatfish.Semantics.SecurityLevels

/-! General lemmas: how to show that an edge is in `Ipsec.topology` and that a tunnel is set up. -/

namespace Solution

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers configs := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  rw [Array.mem_map]
  exact ⟨(name, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {iId rId : PeerId}
    {ic rc : Configuration} {i r : IpsecPeerConfig} {dst : Ip} {pol : Option String}
    (hi : (iId, ic, i) ∈ peers configs) (hr : (rId, rc, r) ∈ peers configs)
    (hk : i.kind = .static (some dst) pol) (hd : r.localAddress = dst) (hne : rId ≠ iId)
    (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    ({ initiator := iId, responder := rId, session := session ic rc i r } : Edge)
      ∈ topology configs := by
  unfold topology
  simp only []
  rw [Array.mem_flatMap]
  refine ⟨(iId, ic, i), hi, ?_⟩
  simp only [hk]
  rw [Array.mem_map]
  refine ⟨(rId, rc, r), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨hr, ?_⟩
  simp [hd, hne, ht]

theorem tunnelSetup_of {configs : Array Configuration} {c d : Configuration} {n m : String}
    {i r : IpsecPeerConfig} {di dr : Ip} {pi pr : Option String}
    (hc : c ∈ configs) (hd : d ∈ configs)
    (hi : (n, i) ∈ c.ipsecPeerConfigs) (hr : (m, r) ∈ d.ipsecPeerConfigs)
    (hki : i.kind = .static (some di) pi) (hkr : r.kind = .static (some dr) pr)
    (hdi : r.localAddress = di) (hdr : i.localAddress = dr)
    (hne : c.hostname ≠ d.hostname)
    (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome)
    (hs1 : (session c d i r).protects = true) (hs2 : (session d c r i).protects = true) :
    TunnelSetup configs c.hostname d.hostname := by
  have pi' := mem_peers hc hi
  have pr' := mem_peers hd hr
  have hne' : ({ host := d.hostname, name := m } : PeerId) ≠ { host := c.hostname, name := n } := by
    intro h; exact hne (congrArg PeerId.host h).symm
  refine ⟨_, mem_topology pi' pr' hki hdi hne' ht, _,
    mem_topology pr' pi' hkr hdr (Ne.symm hne') ht.symm, rfl, rfl, rfl, rfl, hs1, hs2⟩

end Solution
