import solution.Check

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {configs : Array Configuration} {c : Configuration} {n : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (n, p) ∈ c.ipsecPeerConfigs) :
    ((⟨c.hostname, n⟩ : PeerId), c, p) ∈ peers configs := by
  unfold peers
  simp only [Array.mem_flatMap, Array.mem_map]
  exact ⟨c, hc, (n, p), hp, rfl⟩

theorem mem_topology {configs : Array Configuration} {c1 c2 : Configuration} {n1 n2 : String}
    {p1 p2 : IpsecPeerConfig} {d1 : Ip} {pol1 : Option String}
    (hc1 : c1 ∈ configs) (hp1 : (n1, p1) ∈ c1.ipsecPeerConfigs)
    (hc2 : c2 ∈ configs) (hp2 : (n2, p2) ∈ c2.ipsecPeerConfigs)
    (hk : p1.kind = .static (some d1) pol1)
    (hb : (p2.localAddress == d1 && (⟨c2.hostname, n2⟩ : PeerId) != ⟨c1.hostname, n1⟩ &&
          p1.tunnelInterface.isSome == p2.tunnelInterface.isSome) = true) :
    ({ initiator := ⟨c1.hostname, n1⟩, responder := ⟨c2.hostname, n2⟩,
       session := session c1 c2 p1 p2 } : Edge) ∈ topology configs := by
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨_, mem_peers hc1 hp1, ?_⟩
  simp only [hk, Array.mem_map, Array.mem_filter]
  exact ⟨_, ⟨mem_peers hc2 hp2, hb⟩, rfl⟩

theorem tunnelChk_sound {configs : Array Configuration} {g h : String} {i1 k1 i2 k2 : Nat}
    (H : tunnelChk configs g h i1 k1 i2 k2 = true) : TunnelSetup configs g h := by
  unfold tunnelChk at H
  split at H <;> try contradiction
  rename_i c1 c2 hc1 hc2
  split at H <;> try contradiction
  rename_i n1 p1 n2 p2 hp1 hp2
  split at H <;> try contradiction
  rename_i d1 pol1 d2 pol2 hk1 hk2
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨hg, hh⟩, hb1⟩, hb2⟩, hs1⟩, hs2⟩ := H
  have hc1' := Array.mem_of_getElem? hc1
  have hc2' := Array.mem_of_getElem? hc2
  have hp1' := Array.mem_of_getElem? hp1
  have hp2' := Array.mem_of_getElem? hp2
  refine ⟨_, mem_topology hc1' hp1' hc2' hp2' hk1 (by simpa only [Bool.and_eq_true] using hb1),
    _, mem_topology hc2' hp2' hc1' hp1' hk2 (by simpa only [Bool.and_eq_true] using hb2),
    ?_, ?_, rfl, rfl, hs1, hs2⟩
  · simpa using hg
  · simpa using hh

end Company
