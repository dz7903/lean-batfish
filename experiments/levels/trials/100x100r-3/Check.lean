import spec.Model

/-! A Boolean check of `TunnelSetup` between two configurations, and its soundness. -/

namespace Company.Check

open LeanBatfish LeanBatfish.Ipsec

def goodPair (c d : Configuration) (n : String) (i : IpsecPeerConfig) (n' : String)
    (r : IpsecPeerConfig) : Bool :=
  (match i.kind with
   | .static (some dst) _ => dst == r.localAddress
   | _ => false) &&
  (match r.kind with
   | .static (some dst) _ => dst == i.localAddress
   | _ => false) &&
  (i.tunnelInterface.isSome == r.tunnelInterface.isSome) &&
  (PeerId.mk c.hostname n != PeerId.mk d.hostname n') &&
  (session c d i r).protects && (session d c r i).protects

def checkPair (c d : Configuration) : Bool :=
  c.ipsecPeerConfigs.any fun (n, i) => d.ipsecPeerConfigs.any fun (n', r) => goodPair c d n i n' r

theorem mem_peers {configs : Array Configuration} {c : Configuration} {n : String}
    {i : IpsecPeerConfig} (hc : c ∈ configs) (hi : (n, i) ∈ c.ipsecPeerConfigs) :
    (PeerId.mk c.hostname n, c, i) ∈ peers configs := by
  unfold peers
  rw [Array.mem_flatMap]
  exact ⟨c, hc, Array.mem_map.2 ⟨(n, i), hi, rfl⟩⟩

theorem mem_topology {configs : Array Configuration} {c d : Configuration} {n n' : String}
    {i r : IpsecPeerConfig} (hc : c ∈ configs) (hd : d ∈ configs)
    (hi : (n, i) ∈ c.ipsecPeerConfigs) (hr : (n', r) ∈ d.ipsecPeerConfigs)
    (dst : Ip) (pol : Option String) (hk : i.kind = .static (some dst) pol)
    (hdst : dst = r.localAddress) (ht : i.tunnelInterface.isSome = r.tunnelInterface.isSome)
    (hne : PeerId.mk c.hostname n ≠ PeerId.mk d.hostname n') :
    ({ initiator := ⟨c.hostname, n⟩, responder := ⟨d.hostname, n'⟩, session := session c d i r } : Edge)
      ∈ topology configs := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hc hi, ?_⟩
  simp only [hk]
  rw [Array.mem_map]
  refine ⟨(⟨d.hostname, n'⟩, d, r), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers hd hr, ?_⟩
  simp [hdst, ht]
  intro h1 h2
  exact hne (by rw [h1, h2])

theorem tunnelSetup_of_checkPair {configs : Array Configuration} {c d : Configuration}
    (hc : c ∈ configs) (hd : d ∈ configs) (h : checkPair c d = true) :
    TunnelSetup configs c.hostname d.hostname := by
  unfold checkPair at h
  rw [Array.any_eq_true'] at h
  obtain ⟨⟨n, i⟩, hi, h⟩ := h
  rw [Array.any_eq_true'] at h
  obtain ⟨⟨n', r⟩, hr, h⟩ := h
  simp only [goodPair, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  split at h1 <;> try contradiction
  rename_i dst pol hk
  split at h2 <;> try contradiction
  rename_i dst' pol' hk'
  have hne : PeerId.mk c.hostname n ≠ PeerId.mk d.hostname n' := by simpa using h4
  refine ⟨_, mem_topology hc hd hi hr dst pol hk (by simpa using h1) (by simpa using h3) hne,
    _, mem_topology hd hc hr hi dst' pol' hk' (by simpa using h2) (by simp at h3; exact h3.symm)
      (Ne.symm hne), rfl, rfl, rfl, rfl, h5, h6⟩

end Company.Check
