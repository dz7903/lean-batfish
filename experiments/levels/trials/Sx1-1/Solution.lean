import spec.Model
import Std.Data.String.ToNat

namespace SolutionAux
open LeanBatfish LeanBatfish.Ipsec Company

theorem find_map {α} {xs : List Nat} {t : Nat} (ht : t ∈ xs) (key : Nat → String)
    (hk : ∀ a b, key a = key b → a = b) (v : Nat → α) :
    NameMap.find? (xs.map fun a => (key a, v a)).toArray (key t) = some (v t) := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    by_cases hx : key x = key t
    · have := hk _ _ hx; subst this; simp
    · simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact absurd rfl hx
      · have hb : (key x == key t) = false := by simpa using hx
        rw [List.map_cons, List.find?_cons, hb]; exact ih ht

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  simp only [innerName, toString, String.append_left_inj, String.append_assoc, String.append_right_inj] at h
  exact Nat.repr_injective h

def peerOf (s t : Nat) : Peer :=
  { hostname := innerName t 1, address := innerAddress t 1, key := s!"level{1}-{min s t}-{max s t}" }

theorem policies_eq (sites s : Nat) : (innerGateway sites s 1).ikePhase1Policies =
    ((otherSites sites s).map fun t => ("TO-" ++ innerName t 1, ikePolicy (peerOf s t))).toArray := by
  simp [innerGateway, gateway, List.map_map, peerOf, Function.comp_def]

theorem find_policy {sites s t : Nat} (ht : t ∈ otherSites sites s) :
    (innerGateway sites s 1).ikePhase1Policies.find? ("TO-" ++ innerName t 1) = some (ikePolicy (peerOf s t)) := by
  rw [policies_eq]
  exact find_map ht (fun t => "TO-" ++ innerName t 1)
    (fun a b h => innerName_inj ((String.append_right_inj _).1 h)) _

theorem key_symm (s t : Nat) : (peerOf s t).key = (peerOf t s).key := by
  simp [peerOf, Nat.min_comm, Nat.max_comm]

theorem find_ike : NameMap.find? #[(ike.name, ike)] ike.name = some ike := by decide
theorem find_p2 : NameMap.find?
    #[(innerProfile.name, ({ pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] } : IpsecPhase2Policy))]
    innerProfile.name = some { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] } := by
  simp [NameMap.find?]
theorem find_esp : NameMap.find? #[(innerProfile.transformSet, innerProfile.esp)] innerProfile.transformSet =
    some innerProfile.esp := by simp [NameMap.find?]

theorem ike_compat : ikeCompatible ike ike = true := by simp [ikeCompatible]
theorem esp_encrypts : innerProfile.esp.encrypts = true := by
  simp [innerProfile, IpsecPhase2Proposal.encrypts]
theorem session_ok {sites s t : Nat} (hs : s ∈ otherSites sites t) (ht : t ∈ otherSites sites s) :
    (session (innerGateway sites s 1) (innerGateway sites t 1)
      (tunnel innerProfile (innerAddress s 1) t (peerOf s t))
      (tunnel innerProfile (innerAddress t 1) s (peerOf t s))).protects = true := by
  have h1 : (peerOf s t).hostname = innerName t 1 := rfl
  have h2 : (peerOf t s).hostname = innerName s 1 := rfl
  simp only [session, tunnel, responderPolicy, Option.bind, h1, h2, find_policy hs, find_policy ht]
  simp [ikePolicy, preSharedKey, keysMatch, key_symm s t, matchingIkeProposal, innerGateway, gateway, Session.protects, Session.established, matchingIpsecProposal, find_ike, find_p2, find_esp]
  simp [ike_compat, Id.run]
  exact esp_encrypts

theorem mem_numbers {t n : Nat} : t ∈ numbers n ↔ 1 ≤ t ∧ t ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, h, rfl⟩; omega
  · intro h; exact ⟨t - 1, by omega, by omega⟩

theorem mem_otherSites {sites s t : Nat} : t ∈ otherSites sites s ↔ t ∈ numbers sites ∧ t ≠ s := by
  simp [otherSites]

theorem gw_mem {sites s : Nat} (hs : s ∈ numbers sites) : innerGateway sites s 1 ∈ configs sites 1 := by
  simp only [configs, List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨1, by simp [numbers], rfl⟩)⟩

theorem peer_mem {sites s t : Nat} (hs : s ∈ numbers sites) (ht : t ∈ otherSites sites s) :
    ((⟨innerName s 1, s!"Tunnel{t}"⟩ : PeerId), innerGateway sites s 1,
      tunnel innerProfile (innerAddress s 1) t (peerOf s t)) ∈ peers (configs sites 1) := by
  simp only [peers, Array.mem_flatMap, Array.mem_map]
  refine ⟨_, gw_mem hs, (s!"Tunnel{t}", tunnel innerProfile (innerAddress s 1) t (peerOf s t)), ?_, rfl⟩
  simp only [innerGateway, gateway, List.mem_toArray, List.map_map, List.mem_map]
  exact ⟨t, ht, rfl⟩

def edge (sites s t : Nat) : Edge where
  initiator := ⟨innerName s 1, s!"Tunnel{t}"⟩
  responder := ⟨innerName t 1, s!"Tunnel{s}"⟩
  session := session (innerGateway sites s 1) (innerGateway sites t 1)
      (tunnel innerProfile (innerAddress s 1) t (peerOf s t))
      (tunnel innerProfile (innerAddress t 1) s (peerOf t s))

theorem edge_mem {sites s t : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites) (hst : s ≠ t) :
    edge sites s t ∈ topology (configs sites 1) := by
  have ht' : t ∈ otherSites sites s := mem_otherSites.2 ⟨ht, Ne.symm hst⟩
  have hs' : s ∈ otherSites sites t := mem_otherSites.2 ⟨hs, hst⟩
  unfold topology
  simp only [Array.mem_flatMap]
  refine ⟨_, peer_mem hs ht', ?_⟩
  simp only [tunnel, Array.mem_map, Array.mem_filter]
  refine ⟨_, ⟨peer_mem ht hs', ?_⟩, rfl⟩
  simp only [tunnel, peerOf, beq_self_eq_true, Option.isSome_some, Bool.and_true, Bool.true_and]
  simp only [bne_iff_ne, ne_eq, PeerId.mk.injEq, not_and]
  intro h; exact absurd (innerName_inj h) (Ne.symm hst)

theorem tunnel_setup {sites s t : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites) (hst : s ≠ t) :
    TunnelSetup (configs sites 1) (innerName s 1) (innerName t 1) :=
  ⟨edge sites s t, edge_mem hs ht hst, edge sites t s, edge_mem ht hs (Ne.symm hst),
    rfl, rfl, rfl, rfl,
    session_ok (mem_otherSites.2 ⟨hs, hst⟩) (mem_otherSites.2 ⟨ht, Ne.symm hst⟩),
    session_ok (mem_otherSites.2 ⟨ht, Ne.symm hst⟩) (mem_otherSites.2 ⟨hs, hst⟩)⟩

end SolutionAux

namespace Company

open LeanBatfish.Ipsec SolutionAux

theorem same_level_tunnels (sites : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites 1) (innerNetworks sites 1) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have hl1 : l = 1 := by simpa [numbers] using hl
  subst hl1
  have hs' := mem_numbers.1 hs
  let t := if s = 1 then 2 else 1
  have ht : t ∈ numbers sites := mem_numbers.2 (by simp only [t]; split <;> omega)
  have hst : s ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t 1, site := t, level := 1 }, ?_, Ne.symm hst, rfl, tunnel_setup hs ht hst⟩
  simp only [innerNetworks, List.mem_flatMap, List.mem_map]
  exact ⟨t, ht, 1, by simp [numbers], rfl⟩

end Company
