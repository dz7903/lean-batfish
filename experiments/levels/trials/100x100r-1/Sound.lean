import solution.Check

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_peers {cs : Array Configuration} {c : Configuration} (hc : c ∈ cs) {n : String}
    {p : IpsecPeerConfig} (hp : (n, p) ∈ c.ipsecPeerConfigs) :
    (({ host := c.hostname, name := n } : PeerId), c, p) ∈ peers cs := by
  unfold peers
  rw [Array.mem_flatMap]
  exact ⟨c, hc, Array.mem_map.2 ⟨(n, p), hp, rfl⟩⟩

theorem mem_topology {cs : Array Configuration} {c d : Configuration} (hc : c ∈ cs) (hd : d ∈ cs)
    {n1 n2 : String} {p q : IpsecPeerConfig} (hp : (n1, p) ∈ c.ipsecPeerConfigs)
    (hq : (n2, q) ∈ d.ipsecPeerConfigs) {x : Ip} {pol : Option String}
    (hk : p.kind = .static (some x) pol) (hx : q.localAddress = x)
    (hne : ¬ (c.hostname = d.hostname ∧ n1 = n2))
    (ht : (p.tunnelInterface.isSome == q.tunnelInterface.isSome) = true) :
    ({ initiator := ⟨c.hostname, n1⟩, responder := ⟨d.hostname, n2⟩, session := session c d p q } : Edge)
      ∈ topology cs := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hc hp, ?_⟩
  simp only [hk]
  rw [Array.mem_map]
  refine ⟨(⟨d.hostname, n2⟩, d, q), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers hd hq, ?_⟩
  simp only [hx, beq_self_eq_true, Bool.true_and, ht, Bool.and_true, bne_iff_ne, ne_eq]
  intro h
  injection h with h1 h2
  exact hne ⟨h1.symm, h2.symm⟩

theorem tunnelSetup_of_edgeOk {cs : Array Configuration} {c d : Configuration} (hc : c ∈ cs)
    (hd : d ∈ cs) {j j' : Nat} (h : edgeOk c d j j' = true) :
    TunnelSetup cs c.hostname d.hostname := by
  unfold edgeOk at h
  split at h
  · rename_i n1 p n2 q hp hq
    have hp' := Array.mem_of_getElem? hp
    have hq' := Array.mem_of_getElem? hq
    split at h
    · rename_i x pol y pol' hk hk'
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
      obtain ⟨⟨⟨⟨⟨hx, hy⟩, hne⟩, ht⟩, h1⟩, h2⟩ := h
      refine ⟨_, mem_topology hc hd hp' hq' hk hx hne ht, _,
        mem_topology hd hc hq' hp' hk' hy ?_ ?_, rfl, rfl, rfl, rfl, h1, h2⟩
      · intro ⟨a, b⟩; exact hne ⟨a.symm, b.symm⟩
      · rw [Bool.beq_comm]; exact ht
    · simp at h
  · simp at h

end Company
