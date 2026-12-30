import solution.Names

namespace Company
open LeanBatfish LeanBatfish.Ipsec

def innerPeer (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l, key := s!"level{l}-{min s t}-{max s t}" }

def innerTunnel (s t l : Nat) : IpsecPeerConfig :=
  tunnel innerProfile (innerAddress s l) t (innerPeer s t l)

theorem innerGateway_eq (sites s l : Nat) : innerGateway sites s l =
    gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites sites s).map fun t => (t, innerPeer s t l)) := rfl

theorem find_map {α β : Type} (L : List α) (f : α → String) (g : α → β) (name : String) (v : β)
    (hex : ∃ x ∈ L, f x = name) (hall : ∀ x ∈ L, f x = name → g x = v) :
    NameMap.find? (L.map fun x => (f x, g x)).toArray name = some v := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  induction L with
  | nil => simp at hex
  | cons y L ih =>
    by_cases hy : f y = name
    · simp [hy, hall y List.mem_cons_self hy]
    · have hex' : ∃ x ∈ L, f x = name := by
        obtain ⟨x, hx, hfx⟩ := hex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hfx hy
        · exact ⟨x, hx, hfx⟩
      have := ih hex' (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [List.map_cons, List.find?_cons_of_neg (by simpa using hy)]
      exact this

theorem innerPolicy (sites s t l : Nat) (ht : t ∈ otherSites sites s) :
    NameMap.find? (innerGateway sites s l).ikePhase1Policies ("TO-" ++ innerName t l) =
      some (ikePolicy (innerPeer s t l)) := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map]
  apply find_map
  · exact ⟨t, ht, rfl⟩
  · intro x _ hx
    simp at hx
    have := innerName_inj hx
    subst this; rfl

theorem innerGateway_ike (sites s l : Nat) :
    (innerGateway sites s l).ikePhase1Proposals = #[(ike.name, ike)] := rfl
theorem innerGateway_p2pol (sites s l : Nat) :
    (innerGateway sites s l).ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })] := rfl
theorem innerGateway_p2prop (sites s l : Nat) :
    (innerGateway sites s l).ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)] :=
  rfl

theorem innerSession (sites s t l : Nat) (hs : s ∈ otherSites sites t) (ht : t ∈ otherSites sites s) :
    (session (innerGateway sites s l) (innerGateway sites t l) (innerTunnel s t l)
      (innerTunnel t s l)).protects = true := by
  have h1 := innerPolicy sites s t l ht
  have h2 := innerPolicy sites t s l hs
  have hk : (innerPeer t s l).key = (innerPeer s t l).key := by
    simp only [innerPeer, Nat.min_comm t s, Nat.max_comm t s]
  simp only [session, innerTunnel, tunnel, responderPolicy]
  simp only [innerPeer, Option.bind_some] at h1 h2 ⊢
  rw [h1, h2]
  simp only [innerGateway_p2pol, ikePolicy, preSharedKey]
  simp only [innerPeer] at hk
  rw [hk]
  simp only [matchingIkeProposal, matchingIpsecProposal, innerGateway_ike, innerGateway_p2prop, keysMatch]
  generalize innerAddress s l = a1
  generalize innerAddress t l = a2
  simp
  clear h1 h2 hk hs ht a1 a2
  simp [NameMap.find?, ikeCompatible, Session.protects, Session.established, IpsecPhase2Proposal.encrypts, innerProfile, ike]

end Company
