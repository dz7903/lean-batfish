import spec.Model
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem find_map_list {α : Type} (k : Nat → String) (v : Nat → α) {t : Nat}
    (hinj : ∀ a, k a = k t → a = t) : ∀ (L : List Nat), t ∈ L →
    (L.map (fun a => (k a, v a))).find? (fun p => p.1 == k t) = some (k t, v t)
  | [], ht => by simp at ht
  | x :: xs, ht => by
    by_cases hx : k x = k t
    · have := hinj x hx; subst this; simp
    · have hb : (k x == k t) = false := by simpa using hx
      have ht' : t ∈ xs := by
        simp at ht
        rcases ht with h | h
        · subst h; simp at hx
        · exact h
      rw [List.map_cons, List.find?_cons, hb]
      exact find_map_list k v hinj xs ht'

theorem find_map {α : Type} (L : List Nat) (k : Nat → String) (v : Nat → α) {t : Nat}
    (hinj : ∀ a, k a = k t → a = t) (ht : t ∈ L) :
    NameMap.find? (L.map (fun a => (k a, v a))).toArray (k t) = some (v t) := by
  unfold NameMap.find?
  rw [List.find?_toArray, find_map_list k v hinj L ht]; rfl

theorem toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa [Nat.ofDigitChars_toDigits] using this

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  have h2 := congrArg String.toList h
  simp [innerName] at h2
  exact toDigits_inj h2
def peerOf (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

theorem policies_eq (sites s l : Nat) : (innerGateway sites s l).ikePhase1Policies =
    ((otherSites sites s).map fun a => ("TO-" ++ innerName a l, ikePolicy (peerOf s a l))).toArray := by
  simp [innerGateway, gateway, List.map_map, peerOf]


theorem peerConfigs_eq (sites s l : Nat) : (innerGateway sites s l).ipsecPeerConfigs =
    ((otherSites sites s).map fun a => (s!"Tunnel{a}",
      tunnel innerProfile (innerAddress s l) a (peerOf s a l))).toArray := by
  simp [innerGateway, gateway, List.map_map, peerOf]


theorem session_ok (sites s t l : Nat) (hs : s ∈ otherSites sites t) (ht : t ∈ otherSites sites s) :
    (session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (peerOf s t l))
      (tunnel innerProfile (innerAddress t l) s (peerOf t s l))).protects = true := by
  have h1 := find_map (otherSites sites s) (fun a => "TO-" ++ innerName a l)
    (fun a => ikePolicy (peerOf s a l)) (t := t)
    (fun a h => innerName_inj ((String.append_right_inj _).1 h)) ht
  have h2 := find_map (otherSites sites t) (fun a => "TO-" ++ innerName a l)
    (fun a => ikePolicy (peerOf t a l)) (t := s)
    (fun a h => innerName_inj ((String.append_right_inj _).1 h)) hs
  rw [← policies_eq] at h1 h2
  simp only [session, responderPolicy, tunnel, peerOf, Option.bind_some] at h1 h2 ⊢
  rw [Nat.min_comm t s, Nat.max_comm t s] at h2
  rw [h1, h2]
  simp [innerGateway, gateway, matchingIkeProposal, keysMatch, matchingIpsecProposal, ikePolicy, preSharedKey, ike, innerProfile, NameMap.find?, Session.protects, Session.established, IpsecPhase2Proposal.encrypts, ikeCompatible]

theorem mem_configs {sites levels s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

def edgeOf (sites s t l : Nat) : Edge where
  initiator := ⟨innerName s l, s!"Tunnel{t}"⟩
  responder := ⟨innerName t l, s!"Tunnel{s}"⟩
  session := session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (peerOf s t l))
      (tunnel innerProfile (innerAddress t l) s (peerOf t s l))

theorem mem_peers {sites levels s t l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels)
    (ht : t ∈ otherSites sites s) :
    ((⟨innerName s l, s!"Tunnel{t}"⟩ : PeerId), innerGateway sites s l,
      tunnel innerProfile (innerAddress s l) t (peerOf s t l)) ∈ peers (configs sites levels) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨_, mem_configs hs hl, ?_⟩
  rw [Array.mem_map]
  refine ⟨(s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (peerOf s t l)), ?_, rfl⟩
  rw [peerConfigs_eq, List.mem_toArray, List.mem_map]
  exact ⟨t, ht, rfl⟩

theorem mem_topology {sites levels s t l : Nat} (hs : s ∈ numbers sites) (ht : t ∈ numbers sites)
    (hl : l ∈ numbers levels) (hst : s ≠ t) (hts : t ∈ otherSites sites s) (hss : s ∈ otherSites sites t) :
    edgeOf sites s t l ∈ topology (configs sites levels) := by
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hs hl hts, ?_⟩
  simp only [tunnel, peerOf]
  rw [Array.mem_map]
  refine ⟨(⟨innerName t l, s!"Tunnel{s}"⟩, innerGateway sites t l,
    tunnel innerProfile (innerAddress t l) s (peerOf t s l)), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers ht hl hss, ?_⟩
  have hne : innerName t l ≠ innerName s l := fun h => hst (innerName_inj h).symm
  simp [hne, tunnel]

theorem same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) :
    SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  let t := if s = 1 then 2 else 1
  have hst : s ≠ t := by simp only [t]; split <;> omega
  have hsn : s ∈ numbers sites := hs
  have ht : t ∈ numbers sites := by
    simp only [numbers, List.mem_map, List.mem_range] at hs ⊢
    obtain ⟨a, ha, rfl⟩ := hs
    simp only [t]; split
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨0, by omega, rfl⟩
  have hts : t ∈ otherSites sites s := by simp [otherSites, ht, Ne.symm hst]
  have hss : s ∈ otherSites sites t := by simp [otherSites, hsn, hst]
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, Ne.symm hst, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · exact ⟨edgeOf sites s t l, mem_topology hsn ht hl hst hts hss,
      edgeOf sites t s l, mem_topology ht hsn hl (Ne.symm hst) hss hts,
      rfl, rfl, rfl, rfl, session_ok sites s t l hss hts, session_ok sites t s l hts hss⟩

end Company
