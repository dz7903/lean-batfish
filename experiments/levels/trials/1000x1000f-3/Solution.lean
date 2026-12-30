import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem toString_inj_bound : ∀ a, a < 1001 → ∀ b, b < 1001 → toString a = toString b → a = b := by
  native_decide

theorem mem_numbers {n x : Nat} : x ∈ numbers n ↔ 1 ≤ x ∧ x ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - 1, by omega, by omega⟩

theorem innerName_inj {s t l : Nat} (hs : s ≤ 1000) (ht : t ≤ 1000)
    (h : innerName s l = innerName t l) : s = t := by
  unfold innerName at h
  simp only [String.append_left_inj, String.append_right_inj] at h
  exact toString_inj_bound s (by omega) t (by omega) h

theorem nameMap_find {β : Type} (M : List (String × β)) (k : String) (v : β) (hm : (k, v) ∈ M)
    (hu : ∀ p ∈ M, p.1 = k → p.2 = v) : NameMap.find? M.toArray k = some v := by
  unfold NameMap.find?
  rw [List.find?_toArray]
  cases h : List.find? (fun (p : String × β) => p.1 == k) M with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h _ hm)
  | some x =>
    have h1 := List.find?_some h
    have h2 := List.mem_of_find?_eq_some h
    simp only [beq_iff_eq] at h1
    simp [hu x h2 h1]


/-- The peer that the inner gateway of level `l` at site `s` has at site `t`. -/
def innerPeer (s t l : Nat) : Peer :=
  { hostname := innerName t l, address := innerAddress t l
    key := s!"level{l}-{min s t}-{max s t}" }

theorem innerGateway_eq (N s l : Nat) :
    innerGateway N s l = gateway (innerName s l) (innerAddress s l) innerProfile
      ((otherSites N s).map fun t => (t, innerPeer s t l)) := rfl

theorem mem_otherSites {N s t : Nat} : t ∈ otherSites N s ↔ (1 ≤ t ∧ t ≤ N) ∧ t ≠ s := by
  simp [otherSites, List.mem_filter, mem_numbers]

theorem find_policy {N s t l : Nat} (hN : N ≤ 1000) (ht : t ∈ otherSites N s) :
    (innerGateway N s l).ikePhase1Policies.find? ("TO-" ++ innerName t l) =
      some (ikePolicy (innerPeer s t l)) := by
  rw [innerGateway_eq]
  simp only [gateway, List.map_map]
  apply nameMap_find
  · simp only [List.mem_map, Function.comp_def]
    exact ⟨t, ht, rfl⟩
  · simp only [List.mem_map, Function.comp_def]
    rintro p ⟨u, hu, rfl⟩ h
    simp only [String.append_right_inj, innerPeer] at h
    rw [mem_otherSites] at ht hu
    have := innerName_inj (by omega) (by omega) h
    subst this; rfl

theorem mem_configs {N L s l : Nat} (hs : s ∈ numbers N) (hl : l ∈ numbers L) :
    innerGateway N s l ∈ configs N L := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact ⟨s, hs, Or.inr ⟨l, hl, rfl⟩⟩

theorem mem_peers {N L s t l : Nat} (hs : s ∈ numbers N) (hl : l ∈ numbers L)
    (ht : t ∈ otherSites N s) :
    (({ host := innerName s l, name := s!"Tunnel{t}" } : PeerId), innerGateway N s l,
      tunnel innerProfile (innerAddress s l) t (innerPeer s t l)) ∈ peers (configs N L) := by
  unfold peers
  rw [Array.mem_flatMap]
  refine ⟨_, mem_configs hs hl, ?_⟩
  rw [Array.mem_map]
  refine ⟨(s!"Tunnel{t}", tunnel innerProfile (innerAddress s l) t (innerPeer s t l)), ?_, rfl⟩
  rw [innerGateway_eq]
  simp only [gateway, List.map_map, List.mem_toArray, List.mem_map, Function.comp_def]
  exact ⟨t, ht, rfl⟩

theorem session_protects {N s t l : Nat} (hN : N ≤ 1000) (ht : t ∈ otherSites N s)
    (hs : s ∈ otherSites N t) :
    (session (innerGateway N s l) (innerGateway N t l)
      (tunnel innerProfile (innerAddress s l) t (innerPeer s t l))
      (tunnel innerProfile (innerAddress t l) s (innerPeer t s l))).protects = true := by
  unfold session
  have h1 := find_policy (l := l) hN ht
  have h2 := find_policy (l := l) hN hs
  have e1 : ∀ u, (innerGateway N u l).ikePhase1Proposals = #[(ike.name, ike)] := fun _ => rfl
  have e2 : ∀ u, (innerGateway N u l).ipsecPhase2Policies = #[(innerProfile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[innerProfile.transformSet] })] := fun _ => rfl
  have e3 : ∀ u, (innerGateway N u l).ipsecPhase2Proposals =
      #[(innerProfile.transformSet, innerProfile.esp)] := fun _ => rfl
  simp only [tunnel, responderPolicy, Option.bind, innerPeer] at h1 h2 ⊢
  simp only [h1, h2]
  simp only [matchingIkeProposal, matchingIpsecProposal, e1, e2, e3, ikePolicy, preSharedKey,
    keysMatch, Nat.min_comm t s, Nat.max_comm t s]
  simp only [beq_self_eq_true]
  decide +kernel

theorem edge_mem {s t l : Nat} (hs : s ∈ numbers 1000) (ht : t ∈ numbers 1000)
    (hl : l ∈ numbers 1000) (hst : s ≠ t) :
    ∃ e ∈ topology (configs 1000 1000),
      e.initiator = { host := innerName s l, name := s!"Tunnel{t}" } ∧
      e.responder = { host := innerName t l, name := s!"Tunnel{s}" } ∧
      e.session.protects = true := by
  have hts : t ∈ otherSites 1000 s := mem_otherSites.2 ⟨mem_numbers.1 ht, Ne.symm hst⟩
  have hst' : s ∈ otherSites 1000 t := mem_otherSites.2 ⟨mem_numbers.1 hs, hst⟩
  have hp := session_protects (N := 1000) (l := l) (Nat.le_refl _) hts hst'
  refine ⟨{ initiator := { host := innerName s l, name := s!"Tunnel{t}" }
            responder := { host := innerName t l, name := s!"Tunnel{s}" }
            session := session (innerGateway 1000 s l) (innerGateway 1000 t l)
              (tunnel innerProfile (innerAddress s l) t (innerPeer s t l))
              (tunnel innerProfile (innerAddress t l) s (innerPeer t s l)) },
          ?mem, rfl, rfl, ?prot⟩
  case prot => dsimp only; exact hp
  unfold topology
  simp only
  rw [Array.mem_flatMap]
  refine ⟨_, mem_peers hs hl hts, ?_⟩
  simp only [tunnel, innerPeer]
  rw [Array.mem_map]
  refine ⟨(({ host := innerName t l, name := s!"Tunnel{s}" } : PeerId), innerGateway 1000 t l,
    tunnel innerProfile (innerAddress t l) s (innerPeer t s l)), ?_, rfl⟩
  rw [Array.mem_filter]
  refine ⟨mem_peers ht hl hst', ?_⟩
  simp only [tunnel, innerPeer, beq_self_eq_true, Option.isSome_some, Bool.and_true,
    Bool.true_and, bne_iff_ne, ne_eq, PeerId.mk.injEq, not_and]
  intro h
  have := innerName_inj (mem_numbers.1 ht).2 (mem_numbers.1 hs).2 h
  exact absurd this.symm hst

theorem same_level_tunnels :
    SameLevelTunnels (configs 1000 1000) (innerNetworks 1000 1000) := by
  intro a ha
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  let t := if s = 1 then 2 else 1
  have ht : t ∈ numbers 1000 := by
    rw [mem_numbers]; simp only [t]; split <;> omega
  have hst : s ≠ t := by simp only [t]; split <;> omega
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, Ne.symm hst, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · obtain ⟨e, he, ei, er, ep⟩ := edge_mem hs ht hl hst
    obtain ⟨f, hf, fi, fr, fp⟩ := edge_mem ht hs hl (Ne.symm hst)
    exact ⟨e, he, f, hf, by rw [ei], by rw [er], by rw [fi, er], by rw [fr, ei], ep, fp⟩

end Company
