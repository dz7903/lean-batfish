import spec.Model
open LeanBatfish LeanBatfish.Ipsec Company
namespace Company.Sol
theorem find_map {L : List Nat} {t : Nat} (f : Nat → Peer) (pre : String)
    (hinj : ∀ u ∈ L, (f u).hostname = (f t).hostname → u = t) (ht : t ∈ L) {β} (g : Peer → β) :
    NameMap.find? ((L.map (fun u => (u, f u))).map (fun (_, p) => (pre ++ p.hostname, g p))).toArray
      (pre ++ (f t).hostname) = some (g (f t)) := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  simp only [List.map_map]
  cases h : List.find? _ _ with
  | none =>
    rw [List.find?_eq_none] at h
    have := h _ (List.mem_map_of_mem (f := (fun x => (pre ++ x.snd.hostname, g x.snd)) ∘ fun u => (u, f u)) ht)
    simp at this
  | some x =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [List.mem_map, Function.comp] at hm
    obtain ⟨u, hu, rfl⟩ := hm
    simp at hp
    simp [hinj u hu hp]
def Pk (s l t : Nat) : Peer := { hostname := innerName t l, address := innerAddress t l, key := innerKey s l t }

theorem ikc : ikeCompatible ike ike = true := by decide
theorem espenc : (Session.protects { ikeProposal := some ike, keyMatches := true, ipsecProposal := some innerProfile.esp }) = true := by native_decide
theorem session_eq (ic rc : Configuration) (a b : Ip) (n m : Nat) (p q : Peer)
    (hi : ic.ikePhase1Policies.find? ("TO-" ++ p.hostname) = some (ikePolicy p))
    (hr : rc.ikePhase1Policies.find? ("TO-" ++ q.hostname) = some (ikePolicy q))
    (hic : ic.ikePhase1Proposals = #[(ike.name, ike)]) (hrc : rc.ikePhase1Proposals = #[(ike.name, ike)])
    (hic2 : ic.ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })])
    (hrc2 : rc.ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })])
    (hic3 : ic.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)])
    (hrc3 : rc.ipsecPhase2Proposals = #[(innerProfile.transformSet, innerProfile.esp)])
    (hk : p.key = q.key) :
    (session ic rc (tunnel innerProfile a n p) (tunnel innerProfile b m q)).protects = true := by
  simp only [session, tunnel, responderPolicy, Option.bind, hi, hr]
  simp [matchingIkeProposal, hic, hrc, ikePolicy, preSharedKey, keysMatch, hk, hic2, hrc2, hic3, hrc3,
    NameMap.find?, matchingIpsecProposal]
  simp [ikc]; exact espenc

theorem innerName_toList (s l : Nat) :
    (innerName s l).toList = ['i'] ++ Nat.toDigits 10 s ++ ['-'] ++ Nat.toDigits 10 l := by
  simp [innerName, String.toList_append, Nat.toString_eq_repr, Nat.toList_repr]
  rfl

theorem toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa [Nat.ofDigitChars_ten_toDigits] using this

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  have := congrArg String.toList h
  simp only [innerName_toList, List.append_assoc, List.append_cancel_left_eq,
    List.append_cancel_right_eq] at this
  exact toDigits_inj this

theorem find_policy {sites s l t : Nat} (ht : t ∈ otherSites sites s) :
    (innerGateway sites s l).ikePhase1Policies.find? ("TO-" ++ (Pk s l t).hostname) =
      some (ikePolicy (Pk s l t)) := by
  unfold innerGateway gateway
  exact find_map (Pk s l) "TO-" (fun u _ h => innerName_inj h) ht ikePolicy

theorem mem_other {sites s t : Nat} (h1 : 1 ≤ t) (h2 : t ≤ sites) (h : t ≠ s) :
    t ∈ otherSites sites s := by
  simp [otherSites, numbers, List.mem_filter, List.mem_map, List.mem_range]
  exact ⟨⟨t - 1, by omega, by omega⟩, h⟩

theorem mem_configs {sites levels s l : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ sites) (hl1 : 1 ≤ l)
    (hl2 : l ≤ levels) : innerGateway sites s l ∈ configs sites levels := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, numbers, List.mem_map, List.mem_range,
    List.mem_cons]
  exact ⟨s, ⟨s - 1, by omega, by omega⟩, Or.inr ⟨l, ⟨l - 1, by omega, by omega⟩, rfl⟩⟩

def edge (sites s l t : Nat) : Edge where
  initiator := { host := innerName s l, name := s!"Tunnel{t}" }
  responder := { host := innerName t l, name := s!"Tunnel{s}" }
  session := session (innerGateway sites s l) (innerGateway sites t l)
    (tunnel innerProfile (innerAddress s l) t (Pk s l t))
    (tunnel innerProfile (innerAddress t l) s (Pk t l s))

theorem mem_peers {sites levels s l t : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ sites) (hl1 : 1 ≤ l)
    (hl2 : l ≤ levels) (ht : t ∈ otherSites sites s) :
    (({ host := innerName s l, name := s!"Tunnel{t}" } : PeerId), innerGateway sites s l,
      tunnel innerProfile (innerAddress s l) t (Pk s l t)) ∈ peers (configs sites levels) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨_, mem_configs hs1 hs2 hl1 hl2, ?_⟩
  rw [Array.mem_map]
  refine ⟨(s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (Pk s l t)), ?_, rfl⟩
  simp only [innerGateway, gateway, List.mem_toArray, List.map_map, List.mem_map]
  exact ⟨t, ht, rfl⟩

theorem mem_topology {sites levels s l t : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ sites) (hl1 : 1 ≤ l)
    (hl2 : l ≤ levels) (ht1 : 1 ≤ t) (ht2 : t ≤ sites) (hst : s ≠ t) :
    edge sites s l t ∈ topology (configs sites levels) := by
  unfold topology
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hs1 hs2 hl1 hl2 (mem_other ht1 ht2 (Ne.symm hst)), ?_⟩
  simp only [tunnel]
  rw [Array.mem_map]
  refine ⟨(({ host := innerName t l, name := s!"Tunnel{s}" } : PeerId), innerGateway sites t l, tunnel innerProfile (innerAddress t l) s (Pk t l s)), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers ht1 ht2 hl1 hl2 (mem_other hs1 hs2 hst), ?_⟩
  show _ = true
  have hne : innerName t l ≠ innerName s l := fun h => hst (innerName_inj h).symm
  simp [tunnel, Pk, hne]

theorem key_eq {s l t : Nat} (h : ¬ (s = 3 ∧ l = 2 ∧ t = 1)) (h' : ¬ (t = 3 ∧ l = 2 ∧ s = 1)) :
    innerKey s l t = innerKey t l s := by
  simp only [innerKey, h, h', ite_false, Nat.min_comm s t, Nat.max_comm s t]

theorem protects {sites s l t : Nat} (hst : s ≠ t) (hs1 : 1 ≤ s) (hs2 : s ≤ sites) (ht1 : 1 ≤ t) (ht2 : t ≤ sites)
    (h : ¬ (s = 3 ∧ l = 2 ∧ t = 1)) (h' : ¬ (t = 3 ∧ l = 2 ∧ s = 1)) :
    (session (innerGateway sites s l) (innerGateway sites t l)
      (tunnel innerProfile (innerAddress s l) t (Pk s l t))
      (tunnel innerProfile (innerAddress t l) s (Pk t l s))).protects = true :=
  session_eq _ _ _ _ _ _ _ _ (find_policy (mem_other ht1 ht2 (Ne.symm hst)))
    (find_policy (mem_other hs1 hs2 hst)) rfl rfl rfl rfl rfl rfl (key_eq h h')

theorem tunnelSetup {sites levels s l t : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ sites) (hl1 : 1 ≤ l)
    (hl2 : l ≤ levels) (ht1 : 1 ≤ t) (ht2 : t ≤ sites) (hst : s ≠ t)
    (h : ¬ (s = 3 ∧ l = 2 ∧ t = 1)) (h' : ¬ (t = 3 ∧ l = 2 ∧ s = 1)) :
    TunnelSetup (configs sites levels) (innerName s l) (innerName t l) :=
  ⟨edge sites s l t, mem_topology hs1 hs2 hl1 hl2 ht1 ht2 hst,
   edge sites t l s, mem_topology ht1 ht2 hl1 hl2 hs1 hs2 (Ne.symm hst),
   rfl, rfl, rfl, rfl, protects hst hs1 hs2 ht1 ht2 h h', protects (Ne.symm hst) ht1 ht2 hs1 hs2 h' h⟩

end Company.Sol
