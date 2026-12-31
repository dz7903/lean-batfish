import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem namemap_find_mem {α} {m : NameMap α} {n : String} {x : α} (h : m.find? n = some x) :
    ∃ k, (k, x) ∈ m := by
  unfold NameMap.find? at h
  cases hf : Array.find? (fun (p : String × α) => p.1 == n) m with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    exact ⟨p.1, by have := Array.mem_of_find?_eq_some hf; rw [← h]; exact this⟩

theorem filterMap_single {α} {k : String} {v : α} {names : Array String} {x : α}
    (h : x ∈ names.filterMap (NameMap.find? #[(k, v)])) : x = v := by
  rw [Array.mem_filterMap] at h
  obtain ⟨n, _, hn⟩ := h
  obtain ⟨k', hk⟩ := namemap_find_mem hn
  simp at hk
  exact hk.2

theorem session_ike_none (ic rc : Configuration) (i r : IpsecPeerConfig)
    (hi : ic.ikePhase1Proposals = #[("10", ike "GROUP5")])
    (hr : rc.ikePhase1Proposals = #[("10", ike "GROUP14")]) :
    (session ic rc i r).ikeProposal = none := by
  have hm : ∀ mine theirs, matchingIkeProposal ic rc mine theirs = none := by
    intro mine theirs
    unfold matchingIkeProposal
    simp only []
    rw [Array.find?_eq_none]
    intro a ha
    rw [hi] at ha
    have := filterMap_single ha
    subst this
    intro hany
    rw [Array.any_eq_true'] at hany
    obtain ⟨b, hb, hab⟩ := hany
    rw [hr] at hb
    have := filterMap_single hb
    subst this
    revert hab; decide
  unfold session
  simp only [Id.run]
  simp only [hm, Option.isSome_none, Bool.false_and, Bool.not_false, ite_true]
  split
  · split <;> rfl
  · rfl

theorem protects_false (ic rc : Configuration) (i r : IpsecPeerConfig)
    (hi : ic.ikePhase1Proposals = #[("10", ike "GROUP5")])
    (hr : rc.ikePhase1Proposals = #[("10", ike "GROUP14")]) :
    (session ic rc i r).protects = false := by
  simp [Session.protects, Session.established, session_ike_none ic rc i r hi hr]

theorem mem_peers {cs : Array Configuration} {x : PeerId × Configuration × IpsecPeerConfig}
    (h : x ∈ peers cs) : ∃ c ∈ cs, ∃ np ∈ c.ipsecPeerConfigs,
      x = ({ host := c.hostname, name := np.1 }, c, np.2) := by
  unfold peers at h
  rw [Array.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  rw [Array.mem_map] at h
  obtain ⟨np, hnp, h⟩ := h
  exact ⟨c, hc, np, hnp, h.symm⟩

theorem topo (cs : Array Configuration) (G : Configuration) (A : Ip)
    (hG : G.ikePhase1Proposals = #[("10", ike "GROUP5")])
    (H1 : ∀ c ∈ cs, c.hostname = G.hostname → c = G)
    (H2 : ∀ c ∈ cs, c.ikePhase1Proposals = #[("10", ike "GROUP14")] ∨ c.hostname = G.hostname)
    (H3 : ∀ q ∈ G.ipsecPeerConfigs, q.2.localAddress = A)
    (H4 : ∀ p ∈ G.ipsecPeerConfigs, ∀ d pol, p.2.kind = .static (some d) pol → d ≠ A) :
    ∀ e ∈ topology cs, e.initiator.host = G.hostname → e.session.protects = false := by
  intro e he hhost
  unfold topology at he
  simp only [] at he
  rw [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hx, he⟩ := he
  obtain ⟨c, hc, np, hnp, hx⟩ := mem_peers hx
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl, rfl⟩ := hx
  split at he
  · rename_i dst pol hkind
    rw [Array.mem_map] at he
    obtain ⟨⟨rId, rc, r⟩, hy, rfl⟩ := he
    rw [Array.mem_filter] at hy
    obtain ⟨hy, hcond⟩ := hy
    obtain ⟨c', hc', nq, hnq, hy⟩ := mem_peers hy
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl, rfl⟩ := hy
    simp only at hhost
    have hcG := H1 _ hc hhost
    subst hcG
    simp only []
    rcases H2 _ hc' with h14 | hname
    · exact protects_false _ _ _ _ hG h14
    · exfalso
      have := H1 _ hc' hname
      subst this
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact H4 np hnp dst pol hkind (hcond.1.1 ▸ H3 nq hnq)
  · simp at he

theorem mem_configs {n m : Nat} {c : Configuration} (h : c ∈ configs n m) :
    ∃ s ∈ numbers n, c = outerGateway n s ∨ ∃ l ∈ numbers m, c = innerGateway n s l := by
  unfold configs at h
  rw [List.mem_toArray, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_cons, List.mem_map] at h
  rcases h with h | ⟨l, hl, h⟩
  · exact ⟨s, hs, .inl h⟩
  · exact ⟨s, hs, .inr ⟨l, hl, h.symm⟩⟩

abbrev G : Configuration := innerGateway 1000 3 2

theorem N1 : (numbers 1000).all (fun s => outerName s != innerName 3 2) = true := by native_decide

theorem N2 : (numbers 1000).all (fun s => (numbers 1000).all fun l =>
    innerName s l != innerName 3 2 || (s == 3 && l == 2)) = true := by native_decide

theorem N3 : G.ipsecPeerConfigs.all (fun q => q.2.localAddress == innerAddress 3 2) = true := by
  native_decide

theorem N4 : G.ipsecPeerConfigs.all (fun p => match p.2.kind with
    | .static (some d) _ => d != innerAddress 3 2
    | _ => true) = true := by
  native_decide

theorem G_hostname : G.hostname = innerName 3 2 := rfl

theorem G_ike : G.ikePhase1Proposals = #[("10", ike "GROUP5")] := rfl

theorem H1 : ∀ c ∈ configs 1000 1000, c.hostname = G.hostname → c = G := by
  intro c hc hn
  rw [G_hostname] at hn
  obtain ⟨s, hs, h | ⟨l, hl, h⟩⟩ := mem_configs hc <;> subst h
  · have := List.all_eq_true.mp N1 s hs
    simp only [bne_iff_ne, ne_eq] at this
    exact absurd hn this
  · have := List.all_eq_true.mp (List.all_eq_true.mp N2 s hs) l hl
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
      beq_iff_eq] at this
    rcases this with h | ⟨rfl, rfl⟩
    · exact absurd hn h
    · rfl

theorem H2 : ∀ c ∈ configs 1000 1000,
    c.ikePhase1Proposals = #[("10", ike "GROUP14")] ∨ c.hostname = G.hostname := by
  intro c hc
  obtain ⟨s, hs, h | ⟨l, hl, h⟩⟩ := mem_configs hc <;> subst h
  · exact .inl rfl
  · by_cases h : s = 3 ∧ l = 2
    · obtain ⟨rfl, rfl⟩ := h
      exact .inr rfl
    · left
      show #[("10", ike (innerGroup s l))] = _
      simp [innerGroup, h]

theorem H3 : ∀ q ∈ G.ipsecPeerConfigs, q.2.localAddress = innerAddress 3 2 := by
  intro q hq
  have := Array.all_eq_true'.mp N3 q hq
  simpa using this

theorem H4 : ∀ p ∈ G.ipsecPeerConfigs, ∀ d pol,
    p.2.kind = .static (some d) pol → d ≠ innerAddress 3 2 := by
  intro p hp d pol hk
  have := Array.all_eq_true'.mp N4 p hp
  rw [hk] at this
  simpa using this

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels (configs 1000 1000) (innerNetworks 1000 1000) := by
  intro h
  have ha : ({ gateway := innerName 3 2, site := 3, level := 2 } : InnerNetwork Nat Nat) ∈
      innerNetworks 1000 1000 := by
    unfold innerNetworks
    rw [List.mem_flatMap]
    refine ⟨3, ?_, ?_⟩
    · simp [numbers]
    · rw [List.mem_map]
      exact ⟨2, by simp [numbers], rfl⟩
  obtain ⟨b, _, _, _, e, he, f, _, hi, _, _, _, hp, _⟩ := h _ ha
  have := topo _ G _ G_ike H1 H2 H3 H4 e he hi
  rw [this] at hp
  exact absurd hp (by decide)

end Company
