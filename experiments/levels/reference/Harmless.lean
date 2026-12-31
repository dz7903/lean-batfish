import solution.Edges

/-! The reference proof for the fault `harmless`: `i3-2` and `i1-2` have no tunnel, but each has one with
`i2-2`. Adapted from an agent's proof for the network without a fault (`trials/1000x1000f-2`). -/

namespace Company.Reference

open LeanBatfish Ipsec

theorem find_map {α : Type} (xs : List Nat) (k : Nat → String) (v : Nat → α) (x : Nat)
    (hk : ∀ u, k u = k x → u = x) (hx : x ∈ xs) :
    NameMap.find? (xs.map fun u => (k u, v u)).toArray (k x) = some (v x) := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  cases h : List.find? (fun (p : String × α) => p.1 == k x) (xs.map fun u => (k u, v u)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h (k x, v x) (List.mem_map.mpr ⟨x, hx, rfl⟩))
  | some y =>
    have hp := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
    simp at hp
    rw [hk u hp]; rfl

theorem mem_topology (configs : Array Configuration) (ic rc : Configuration) (iname rname : String)
    (i r : IpsecPeerConfig) (dst : Ip) (pol : Option String)
    (hic : ic ∈ configs) (hrc : rc ∈ configs)
    (hi : (iname, i) ∈ ic.ipsecPeerConfigs) (hr : (rname, r) ∈ rc.ipsecPeerConfigs)
    (hkind : i.kind = .static (some dst) pol) (hdst : r.localAddress = dst)
    (hne : ic.hostname ≠ rc.hostname) (htun : i.tunnelInterface.isSome = r.tunnelInterface.isSome) :
    { initiator := ⟨ic.hostname, iname⟩, responder := ⟨rc.hostname, rname⟩,
      session := session ic rc i r : Edge } ∈ topology configs := by
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨(⟨ic.hostname, iname⟩, ic, i), ?_, ?_⟩
  · unfold peers; simp only [Array.mem_flatMap, Array.mem_map]
    exact ⟨ic, hic, (iname, i), hi, rfl⟩
  · simp only [hkind, Array.mem_map, Array.mem_filter]
    refine ⟨(⟨rc.hostname, rname⟩, rc, r), ⟨?_, ?_⟩, rfl⟩
    · unfold peers; simp only [Array.mem_flatMap, Array.mem_map]
      exact ⟨rc, hrc, (rname, r), hr, rfl⟩
    · simp [hdst, htun]; intro h; exact absurd h.symm hne

def ipeer (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l, key := innerKey s l t }

theorem innerGateway_eq (sites s l : Nat) : innerGateway sites s l =
    gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites sites s).map fun t => (t, ipeer s t l)) := rfl

theorem policies_find (sites s t l : Nat) (ht : t ∈ otherSites sites s) :
    (innerGateway sites s l).ikePhase1Policies.find? ("TO-" ++ innerName t l) =
      some (ikePolicy (ipeer s t l)) := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map]
  exact find_map _ (fun u => "TO-" ++ innerName u l) (fun u => ikePolicy (ipeer s u l)) t
    (fun u h => (innerName_inj (String.append_right_inj _ |>.mp h)).1) ht

theorem ike_match (a b : Configuration) (ha : a.ikePhase1Proposals = #[(ike.name, ike)])
    (hb : b.ikePhase1Proposals = #[(ike.name, ike)]) :
    matchingIkeProposal a b #[ike.name] #[ike.name] = some ike := by
  unfold matchingIkeProposal; rw [ha, hb]; simp [NameMap.find?, ikeCompatible]

theorem ipsec_match (a b : Configuration)
    (ha : a.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)])
    (hb : b.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)]) :
    matchingIpsecProposal a b #[innerProfile.transformSet] #[innerProfile.transformSet] =
      some innerProfile.esp := by
  unfold matchingIpsecProposal; rw [ha, hb]; simp [NameMap.find?]

theorem session_protects (sites s t l : Nat) (hs : s ∈ otherSites sites t) (ht : t ∈ otherSites sites s)
    (hkey : innerKey t l s = innerKey s l t) :
    (session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (ipeer s t l))
      (tunnel innerProfile (innerAddress t l) s (ipeer t s l))).protects = true := by
  have h1 := policies_find sites s t l ht
  have h2 := policies_find sites t s l hs
  simp only [ipeer, hkey] at h1 h2
  have hm := ike_match (innerGateway sites s l) (innerGateway sites t l) rfl rfl
  have hp := ipsec_match (innerGateway sites s l) (innerGateway sites t l) rfl rfl
  unfold session
  simp [tunnel, responderPolicy, h1, h2, ipeer, ikePolicy, hm, preSharedKey, keysMatch, hkey]
  have hq : ∀ u, (innerGateway sites u l).ipsecPhase2Policies.find? innerProfile.name =
      some { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] } := by
    intro u; show NameMap.find? #[(innerProfile.name, _)] _ = _; simp [NameMap.find?]
  simp only [hq]
  simp only [hp]
  simp [Session.protects, Session.established, IpsecPhase2Proposal.encrypts, innerProfile]

theorem mem_otherSites {sites s t : Nat} : t ∈ otherSites sites s ↔ t ∈ numbers sites ∧ t ≠ s := by
  simp [otherSites]

theorem gateway_mem (sites levels s l : Nat) (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

theorem peer_mem (sites s t l : Nat) (ht : t ∈ otherSites sites s) :
    (s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (ipeer s t l)) ∈
      (innerGateway sites s l).ipsecPeerConfigs := by
  rw [innerGateway_eq]
  simp only [gateway, List.mem_toArray, List.map_map, List.mem_map]
  exact ⟨t, ht, rfl⟩

theorem tunnelSetup (sites levels s t l : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hl : l ∈ numbers levels) (hst : s ≠ t) (hkey : innerKey t l s = innerKey s l t) :
    TunnelSetup (configs sites levels) (innerName s l) (innerName t l) := by
  have hts : t ∈ otherSites sites s := mem_otherSites.mpr ⟨ht, Ne.symm hst⟩
  have hst' : s ∈ otherSites sites t := mem_otherSites.mpr ⟨hs, hst⟩
  have hne : innerName s l ≠ innerName t l := fun h => hst (innerName_inj h).1
  exact ⟨_, mem_topology _ _ _ _ _ _ _ (innerAddress t l) _
      (gateway_mem sites levels s l hs hl) (gateway_mem sites levels t l ht hl)
      (peer_mem sites s t l hts) (peer_mem sites t s l hst') rfl rfl hne rfl,
    _, mem_topology _ _ _ _ _ _ _ (innerAddress s l) _
      (gateway_mem sites levels t l ht hl) (gateway_mem sites levels s l hs hl)
      (peer_mem sites t s l hst') (peer_mem sites s t l hts) rfl rfl (Ne.symm hne) rfl,
    rfl, rfl, rfl, rfl, session_protects sites s t l hst' hts hkey, session_protects sites t s l hts hst' hkey.symm⟩

theorem same_level_tunnels (S L : Nat) (h : 3 ≤ S) : SameLevelTunnels (configs S L) (innerNetworks S L) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have hs' := mem_numbers.mp hs
  have : ∃ t ∈ numbers S, s ≠ t ∧ innerKey t l s = innerKey s l t := by
    by_cases h1 : s = 1 ∨ s = 3
    · exact ⟨2, mem_numbers.mpr (by omega), by omega, by
        simp [innerKey, Nat.min_comm, Nat.max_comm]⟩
    · refine ⟨1, mem_numbers.mpr (by omega), by omega, ?_⟩
      have : s ≠ 3 := by omega
      simp [innerKey, this, Nat.min_comm, Nat.max_comm]
  obtain ⟨t, ht, hst, hkey⟩ := this
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, Ne.symm hst, rfl,
    tunnelSetup S L s t l hs ht hl hst hkey⟩
  simp only [innerNetworks, List.mem_flatMap, List.mem_map]
  exact ⟨t, ht, l, hl, rfl⟩

end Company.Reference
