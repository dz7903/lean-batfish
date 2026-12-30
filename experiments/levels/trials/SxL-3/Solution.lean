import spec.Model
import Std.Data.String.ToNat

namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  simp only [innerName] at h
  have := congrArg String.toList h
  simp at this
  apply Nat.repr_injective
  apply String.toList_inj.mp
  simpa [Nat.toList_repr] using this

theorem toName_inj {s t l : Nat} (h : "TO-" ++ innerName s l = "TO-" ++ innerName t l) : s = t :=
  innerName_inj (by simpa using h)

theorem find_map {β α : Type} (xs : List β) (f : β → String × α) (t : β) (name : String)
    (ht : t ∈ xs) (hk : (f t).1 = name) (hinj : ∀ u ∈ xs, (f u).1 = name → f u = f t) :
    NameMap.find? (xs.map f).toArray name = some (f t).2 := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  induction xs with
  | nil => simp at ht
  | cons x xs ih =>
    by_cases hx : (f x).1 = name
    · rw [List.map_cons, List.find?_cons]
      have : ((f x).1 == name) = true := by simp [hx]
      rw [this]; simp [hinj x (by simp) hx]
    · rw [List.map_cons, List.find?_cons]
      have : ((f x).1 == name) = false := by simp [hx]
      rw [this]
      apply ih
      · cases ht with
        | head => exact absurd hk hx
        | tail _ h => exact h
      · intro u hu; exact hinj u (by simp [hu])

theorem mem_numbers {x n : Nat} : x ∈ numbers n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem mem_otherSites {x sites s : Nat} : x ∈ otherSites sites s ↔ x ∈ numbers sites ∧ x ≠ s := by
  simp [otherSites]

def innerPeer (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

theorem innerGateway_eq (sites s l : Nat) : innerGateway sites s l =
    gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites sites s).map fun t => (t, innerPeer s t l)) := rfl

theorem policy_find (sites s t l : Nat) (ht : t ∈ otherSites sites s) :
    (innerGateway sites s l).ikePhase1Policies.find? ("TO-" ++ innerName t l) =
      some (ikePolicy (innerPeer s t l)) := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map]
  refine find_map _ _ t _ ht rfl ?_
  intro u _ hu
  simp [innerPeer] at hu
  have := innerName_inj hu
  subst this; rfl


def innerTunnel (s t l : Nat) : IpsecPeerConfig :=
  tunnel innerProfile (innerAddress s l) t (innerPeer s t l)

theorem session_protects (sites s t l : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : s ≠ t) :
    (session (innerGateway sites s l) (innerGateway sites t l) (innerTunnel s t l)
      (innerTunnel t s l)).protects = true := by
  have h1 := policy_find sites s t l (mem_otherSites.mpr ⟨ht, Ne.symm hst⟩)
  have h2 := policy_find sites t s l (mem_otherSites.mpr ⟨hs, hst⟩)
  have hk : (innerPeer s t l).key = (innerPeer t s l).key := by
    simp [innerPeer, Nat.min_comm, Nat.max_comm]
  simp only [session, innerTunnel, tunnel, responderPolicy, Option.bind, Id.run]
  simp only [innerPeer] at h1 h2 ⊢
  simp only [h1, h2]
  rw [Nat.min_comm t s, Nat.max_comm t s]
  simp [ikePolicy, preSharedKey, keysMatch, matchingIkeProposal, matchingIpsecProposal, innerGateway_eq, gateway, NameMap.find?, ike, innerProfile, Session.protects, Session.established, IpsecPhase2Proposal.encrypts, ikeCompatible, pure]

theorem gateway_mem (sites levels s l : Nat) (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

theorem peer_mem (sites levels s t l : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : s ≠ t) (hl : l ∈ numbers levels) :
    (({ host := innerName s l, name := s!"Tunnel{t}" } : PeerId), innerGateway sites s l,
      innerTunnel s t l) ∈ peers (configs sites levels) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨_, gateway_mem sites levels s l hs hl, ?_⟩
  rw [Array.mem_map]
  refine ⟨(s!"Tunnel{t}", innerTunnel s t l), ?_, ?_⟩
  · rw [innerGateway_eq]
    simp only [gateway, List.mem_toArray, List.mem_map]
    exact ⟨(t, innerPeer s t l), ⟨t, mem_otherSites.mpr ⟨ht, Ne.symm hst⟩, rfl⟩, rfl⟩
  · rfl

theorem edge_mem (sites levels s t l : Nat) (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hst : s ≠ t) (hl : l ∈ numbers levels) :
    ({ initiator := { host := innerName s l, name := s!"Tunnel{t}" }
       responder := { host := innerName t l, name := s!"Tunnel{s}" }
       session := session (innerGateway sites s l) (innerGateway sites t l) (innerTunnel s t l)
         (innerTunnel t s l) } : Edge) ∈ topology (configs sites levels) := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, peer_mem sites levels s t l hs ht hst hl, ?_⟩
  simp only [innerTunnel, tunnel]
  rw [Array.mem_map]
  refine ⟨_, Array.mem_filter.mpr ⟨peer_mem sites levels t s l ht hs (Ne.symm hst) hl, ?_⟩, rfl⟩
  simp only [innerTunnel, tunnel, innerPeer, beq_self_eq_true, Option.isSome_some, Bool.and_true,
    Bool.true_and, bne_iff_ne, ne_eq]
  intro h
  exact hst (innerName_inj (congrArg PeerId.host h)).symm

theorem same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  let t := if s = 1 then 2 else 1
  have hs' := mem_numbers.mp hs
  have ht : t ∈ numbers sites := mem_numbers.mpr (by simp only [t]; split <;> omega)
  have hst : s ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, Ne.symm hst, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · exact ⟨_, edge_mem sites levels s t l hs ht hst hl, _, edge_mem sites levels t s l ht hs (Ne.symm hst) hl,
      rfl, rfl, rfl, rfl, session_protects sites s t l hs ht hst,
      session_protects sites t s l ht hs (Ne.symm hst)⟩

end Company
