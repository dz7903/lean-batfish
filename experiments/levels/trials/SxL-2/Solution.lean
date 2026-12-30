import solution.Session

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem mem_numbers {n x : Nat} : x ∈ numbers n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem mem_otherSites {n s t : Nat} : t ∈ otherSites n s ↔ t ∈ numbers n ∧ t ≠ s := by
  simp [otherSites]

theorem innerGateway_mem {sites levels s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

def innerEdge (sites s t l : Nat) : Edge where
  initiator := { host := innerName s l, name := s!"Tunnel{t}" }
  responder := { host := innerName t l, name := s!"Tunnel{s}" }
  session := session (innerGateway sites s l) (innerGateway sites t l) (innerTunnel s t l)
    (innerTunnel t s l)

theorem innerPeer_mem {sites levels s t l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels)
    (ht : t ∈ otherSites sites s) :
    (({ host := innerName s l, name := s!"Tunnel{t}" } : PeerId), innerGateway sites s l,
      innerTunnel s t l) ∈ peers (configs sites levels) := by
  simp only [peers, Array.mem_flatMap, Array.mem_map]
  refine ⟨innerGateway sites s l, innerGateway_mem hs hl, (s!"Tunnel{t}", innerTunnel s t l), ?_, rfl⟩
  rw [innerGateway_eq]
  simp only [gateway, List.mem_toArray, List.mem_map]
  exact ⟨(t, innerPeer s t l), ⟨t, ht, rfl⟩, rfl⟩

theorem innerEdge_mem {sites levels s t l : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hl : l ∈ numbers levels) (hst : s ≠ t) :
    innerEdge sites s t l ∈ topology (configs sites levels) := by
  have hts : t ∈ otherSites sites s := mem_otherSites.mpr ⟨ht, Ne.symm hst⟩
  have hst' : s ∈ otherSites sites t := mem_otherSites.mpr ⟨hs, hst⟩
  simp only [topology, Array.mem_flatMap]
  refine ⟨_, innerPeer_mem hs hl hts, ?_⟩
  simp only [innerTunnel, tunnel, innerPeer, Array.mem_map, Array.mem_filter]
  refine ⟨_, ⟨innerPeer_mem ht hl hst', ?_⟩, rfl⟩
  simp only [innerTunnel, tunnel, innerPeer, beq_self_eq_true, Bool.true_and, Option.isSome_some,
    Bool.and_true, bne_iff_ne, ne_eq]
  intro h
  exact hst (innerName_inj (congrArg PeerId.host h)).symm

theorem same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  let t := if s = 1 then 2 else 1
  have hst : t ≠ s := by simp only [t]; split <;> omega
  have ht : t ∈ numbers sites := by
    rw [mem_numbers] at hs ⊢; simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, hst, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · refine ⟨innerEdge sites s t l, innerEdge_mem hs ht hl (Ne.symm hst),
      innerEdge sites t s l, innerEdge_mem ht hs hl hst, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · exact innerSession sites s t l (mem_otherSites.mpr ⟨hs, Ne.symm hst⟩)
        (mem_otherSites.mpr ⟨ht, hst⟩)
    · exact innerSession sites t s l (mem_otherSites.mpr ⟨ht, hst⟩)
        (mem_otherSites.mpr ⟨hs, Ne.symm hst⟩)

end Company
