import spec.Model

namespace Company.Sol

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name } : PeerId), c, p) ∈ peers configs := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨c, hc, ?_⟩
  rw [Array.mem_map]
  exact ⟨(name, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {ic rc : Configuration}
    {iname rname : String} {i r : IpsecPeerConfig} {dst : Ip} {pol : Option String}
    (hic : ic ∈ configs) (hi : (iname, i) ∈ ic.ipsecPeerConfigs)
    (hrc : rc ∈ configs) (hr : (rname, r) ∈ rc.ipsecPeerConfigs)
    (hkind : i.kind = .static (some dst) pol) (hdst : r.localAddress = dst)
    (hne : ic.hostname ≠ rc.hostname)
    (htun : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    ({ initiator := { host := ic.hostname, name := iname },
       responder := { host := rc.hostname, name := rname },
       session := session ic rc i r } : Edge) ∈ topology configs := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hic hi, ?_⟩
  simp only [hkind]
  rw [Array.mem_map]
  refine ⟨(({ host := rc.hostname, name := rname } : PeerId), rc, r), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers hrc hr, ?_⟩
  simp [hdst, htun]
  intro h; exact absurd h.symm hne

end Company.Sol
