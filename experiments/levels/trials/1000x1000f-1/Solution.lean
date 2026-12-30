import spec.Model
import Std.Data.String.ToNat
open LeanBatfish LeanBatfish.Ipsec
namespace Company

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  unfold innerName at h
  have := congrArg String.toList h
  simp [String.toList_append] at this
  apply Nat.repr_injective
  apply String.toList_injective
  simpa [Nat.toList_repr] using this

theorem find_ikePolicy (peers : List (Nat × Peer)) (n : Nat) (p : Peer) (hp : (n, p) ∈ peers)
    (hu : ∀ q ∈ peers, q.2.hostname = p.hostname → q.2 = p) :
    NameMap.find? (peers.map fun (_, p) => ("TO-" ++ p.hostname, ikePolicy p)).toArray
      ("TO-" ++ p.hostname) = some (ikePolicy p) := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  match h : List.find? _ _ with
  | none =>
    exfalso
    rw [List.find?_eq_none] at h
    exact h _ (List.mem_map.2 ⟨_, hp, rfl⟩) (by simp)
  | some x =>
    have hx := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    obtain ⟨⟨m, q⟩, hq, rfl⟩ := List.mem_map.1 hm
    simp at hx
    have := hu _ hq hx
    simp at this
    simp [this]

theorem session_protects (h1 h2 : String) (a1 a2 : Ip) (ps1 ps2 : List (Nat × Peer))
    (n m : Nat) (p q : Peer) (hp : (m, p) ∈ ps1) (hu1 : ∀ x ∈ ps1, x.2.hostname = p.hostname → x.2 = p)
    (hq : (n, q) ∈ ps2) (hu2 : ∀ x ∈ ps2, x.2.hostname = q.hostname → x.2 = q)
    (hk : p.key = q.key) :
    (session (gateway h1 a1 innerProfile ps1) (gateway h2 a2 innerProfile ps2)
      (tunnel innerProfile a1 n p) (tunnel innerProfile a2 m q)).protects = true := by
  have f1 := find_ikePolicy ps1 m p hp hu1
  have f2 := find_ikePolicy ps2 n q hq hu2
  simp only [session, tunnel, gateway, responderPolicy, Option.bind, f1, f2]
  simp [ikePolicy, preSharedKey, matchingIkeProposal, keysMatch, hk, ike, ikeCompatible,
    NameMap.find?, innerProfile, matchingIpsecProposal, Session.protects, Session.established,
    IpsecPhase2Proposal.encrypts, Id.run, pure]

theorem mem_peers {configs : Array Configuration} {c : Configuration} {name : String}
    {p : IpsecPeerConfig} (hc : c ∈ configs) (hp : (name, p) ∈ c.ipsecPeerConfigs) :
    ({ host := c.hostname, name }, c, p) ∈ peers configs := by
  unfold peers
  exact Array.mem_flatMap.2 ⟨c, hc, Array.mem_map.2 ⟨_, hp, rfl⟩⟩

theorem mem_numbers {n k : Nat} : k ∈ numbers n ↔ 1 ≤ k ∧ k ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨k - 1, by omega, by omega⟩

theorem mem_otherSites {n s t : Nat} : t ∈ otherSites n s ↔ t ∈ numbers n ∧ t ≠ s := by
  simp [otherSites]

def innerPeer (s l t : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

theorem innerGateway_eq (sites s l : Nat) :
    innerGateway sites s l = gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites sites s).map fun t => (t, innerPeer s l t)) := rfl

theorem innerPeer_mem {sites s l t : Nat} (ht : t ∈ otherSites sites s) :
    (t, innerPeer s l t) ∈ (otherSites sites s).map fun t => (t, innerPeer s l t) :=
  List.mem_map.2 ⟨t, ht, rfl⟩

theorem innerPeer_uniq {sites s l t : Nat} :
    ∀ x ∈ (otherSites sites s).map (fun t => (t, innerPeer s l t)),
      x.2.hostname = (innerPeer s l t).hostname → x.2 = innerPeer s l t := by
  intro x hx h
  obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
  simp only [innerPeer] at h
  rw [innerName_inj h]

theorem innerGateway_mem {sites levels s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  unfold configs
  simp only [List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

def innerEdge (sites s t l : Nat) : Edge :=
  { initiator := { host := innerName s l, name := s!"Tunnel{t}" }
    responder := { host := innerName t l, name := s!"Tunnel{s}" }
    session := session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (innerPeer s l t))
      (tunnel innerProfile (innerAddress t l) s (innerPeer t l s)) }

theorem innerEdge_mem {sites levels s t l : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : s ≠ t) (hl : l ∈ numbers levels) :
    innerEdge sites s t l ∈ topology (configs sites levels) := by
  have hts : t ∈ otherSites sites s := mem_otherSites.2 ⟨ht, fun h => hst h.symm⟩
  have hst' : s ∈ otherSites sites t := mem_otherSites.2 ⟨hs, hst⟩
  have pi := mem_peers (name := s!"Tunnel{t}")
    (p := tunnel innerProfile (innerAddress s l) t (innerPeer s l t)) (innerGateway_mem hs hl) (by
      rw [innerGateway_eq]; unfold gateway
      simp only [List.mem_toArray, List.mem_map]
      exact ⟨_, ⟨t, hts, rfl⟩, rfl⟩)
  have pr := mem_peers (name := s!"Tunnel{s}")
    (p := tunnel innerProfile (innerAddress t l) s (innerPeer t l s)) (innerGateway_mem ht hl) (by
      rw [innerGateway_eq]; unfold gateway
      simp only [List.mem_toArray, List.mem_map]
      exact ⟨_, ⟨s, hst', rfl⟩, rfl⟩)
  unfold topology
  refine Array.mem_flatMap.2 ⟨_, pi, ?_⟩
  simp only [tunnel, innerPeer]
  refine Array.mem_map.2 ⟨_, Array.mem_filter.2 ⟨pr, ?_⟩, rfl⟩
  have hne : innerName t l ≠ innerName s l := fun h => hst (innerName_inj h).symm
  simp [tunnel, innerPeer, innerGateway, gateway, hne]

theorem innerEdge_protects {sites s t l : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : s ≠ t) : (innerEdge sites s t l).session.protects = true := by
  have hts : t ∈ otherSites sites s := mem_otherSites.2 ⟨ht, fun h => hst h.symm⟩
  have hst' : s ∈ otherSites sites t := mem_otherSites.2 ⟨hs, hst⟩
  unfold innerEdge
  simp only [innerGateway_eq]
  apply session_protects _ _ _ _ _ _ _ _ _ _ (innerPeer_mem hts) innerPeer_uniq
    (innerPeer_mem hst') innerPeer_uniq
  simp [innerPeer, Nat.min_comm, Nat.max_comm]

theorem same_level_tunnels :
    SameLevelTunnels (configs 1000 1000) (innerNetworks 1000 1000) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have ⟨t, ht, hst⟩ : ∃ t, t ∈ numbers 1000 ∧ s ≠ t := by
    refine ⟨if s = 1 then 2 else 1, ?_, ?_⟩ <;> split <;> simp_all [mem_numbers]
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, fun h => hst h.symm, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · exact ⟨_, innerEdge_mem hs ht hst hl, _, innerEdge_mem ht hs (Ne.symm hst) hl,
      rfl, rfl, rfl, rfl, innerEdge_protects hs ht hst, innerEdge_protects ht hs (Ne.symm hst)⟩

end Company
