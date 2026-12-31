import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem find?_single {α} (n : String) (v x : α) (name : String)
    (h : NameMap.find? #[(n, v)] name = some x) : x = v := by
  unfold NameMap.find? at h
  by_cases hn : n = name <;> simp_all

theorem compat_false (g1 g2 : String) (y : IkePhase1Proposal) (hg : g1 ≠ g2) (hy : y = ike g2) :
    ikeCompatible (ike g1) y = false := by
  subst hy; simp [ikeCompatible, ike, hg]

theorem matching_none (ic rc : Configuration) (g1 g2 : String) (mine theirs : Array String)
    (h1 : ic.ikePhase1Proposals = #[("10", ike g1)]) (h2 : rc.ikePhase1Proposals = #[("10", ike g2)])
    (hg : g1 ≠ g2) : matchingIkeProposal ic rc mine theirs = none := by
  unfold matchingIkeProposal
  simp only [h1, h2]
  rw [Array.find?_eq_none]
  intro x hx
  rw [Array.mem_filterMap] at hx
  obtain ⟨_, _, hx⟩ := hx
  have := find?_single _ _ _ _ hx
  subst this
  rw [Bool.not_eq_true, Array.any_eq_false]
  intro j hj
  have hy := Array.getElem_mem hj
  rw [Array.mem_filterMap] at hy
  obtain ⟨_, _, hy⟩ := hy
  have := find?_single _ _ _ _ hy
  rw [compat_false _ _ _ hg this]; simp

theorem session_not_protects (ic rc : Configuration) (i r : IpsecPeerConfig) (g1 g2 : String)
    (h1 : ic.ikePhase1Proposals = #[("10", ike g1)]) (h2 : rc.ikePhase1Proposals = #[("10", ike g2)])
    (hg : g1 ≠ g2) : (session ic rc i r).protects = false := by
  unfold session
  have hm := fun mine theirs => matching_none ic rc g1 g2 mine theirs h1 h2 hg
  simp only [hm, Option.isSome_none, Bool.false_and, Bool.not_false, ite_true]
  split
  · split <;> rfl
  · rfl

theorem mem_peers {cs : Array Configuration} {x : PeerId × Configuration × IpsecPeerConfig}
    (h : x ∈ peers cs) : x.2.1 ∈ cs ∧ x.1.host = x.2.1.hostname := by
  unfold peers at h
  rw [Array.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  rw [Array.mem_map] at h
  obtain ⟨⟨n, p⟩, _, rfl⟩ := h
  exact ⟨hc, rfl⟩

theorem mem_topology {cs : Array Configuration} {e : Edge} (h : e ∈ topology cs) :
    ∃ x ∈ peers cs, ∃ y ∈ peers cs, e.initiator = x.1 ∧ e.responder = y.1 ∧
      e.session = session x.2.1 y.2.1 x.2.2 y.2.2 := by
  unfold topology at h
  rw [Array.mem_flatMap] at h
  obtain ⟨⟨iId, ic, i⟩, hx, h⟩ := h
  dsimp only at h
  split at h
  · rw [Array.mem_map] at h
    obtain ⟨⟨rId, rc, r⟩, hy, rfl⟩ := h
    rw [Array.mem_filter] at hy
    exact ⟨_, hx, _, hy.1, rfl, rfl, rfl⟩
  · simp at h

theorem mem_configs {n m : Nat} {c : Configuration} (h : c ∈ configs n m) :
    ∃ s ∈ numbers n, c = outerGateway n s ∨ ∃ l ∈ numbers m, c = innerGateway n s l := by
  unfold configs at h
  rw [List.mem_toArray, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_cons, List.mem_map] at h
  rcases h with h | ⟨l, hl, h⟩
  · exact ⟨s, hs, .inl h⟩
  · exact ⟨s, hs, .inr ⟨l, hl, h.symm⟩⟩

theorem inner_names :
    ∀ s ∈ numbers 1000, ∀ l ∈ numbers 1000, (innerGroup s l = "GROUP5" ↔ innerName s l = "i3-2") := by
  native_decide

theorem outer_names : ∀ s ∈ numbers 1000, outerName s ≠ "i3-2" := by
  native_decide

/-- The IKE proposals of each gateway: one, of group GROUP5 exactly for `i3-2`. -/
theorem groups {c : Configuration} (h : c ∈ configs 1000 1000) :
    ∃ g, c.ikePhase1Proposals = #[("10", ike g)] ∧ (g = "GROUP5" ↔ c.hostname = "i3-2") := by
  obtain ⟨s, hs, rfl | ⟨l, hl, rfl⟩⟩ := mem_configs h
  · refine ⟨"GROUP14", rfl, ?_⟩
    have := outer_names s hs
    exact ⟨fun h => by simp at h, fun h => absurd h this⟩
  · exact ⟨innerGroup s l, rfl, inner_names s hs l hl⟩

theorem no_same_level_tunnels :
    ¬ SameLevelTunnels (configs 1000 1000) (innerNetworks 1000 1000) := by
  intro h
  have ha : ({ gateway := "i3-2", site := 3, level := 2 } : InnerNetwork Nat Nat) ∈
      innerNetworks 1000 1000 := by
    unfold innerNetworks
    rw [List.mem_flatMap]
    refine ⟨3, by native_decide, ?_⟩
    rw [List.mem_map]
    exact ⟨2, by native_decide, rfl⟩
  obtain ⟨b, hb, hsite, hlevel, e, he, f, _, hei, her, _, _, hprot, _⟩ := h _ ha
  -- `b` is an inner network of level 2 at another site, so its gateway is not `i3-2`.
  have hbg : b.gateway ≠ "i3-2" := by
    unfold innerNetworks at hb
    rw [List.mem_flatMap] at hb
    obtain ⟨s, hs, hb⟩ := hb
    rw [List.mem_map] at hb
    obtain ⟨l, hl, rfl⟩ := hb
    simp only at hsite hlevel ⊢
    subst hlevel
    intro hn
    have := (inner_names s hs 2 hl).mpr hn
    unfold innerGroup at this
    split at this
    · omega
    · simp at this
  obtain ⟨x, hx, y, hy, hxi, hyr, hs⟩ := mem_topology he
  obtain ⟨hxc, hxh⟩ := mem_peers hx
  obtain ⟨hyc, hyh⟩ := mem_peers hy
  obtain ⟨g1, h1, hg1⟩ := groups hxc
  obtain ⟨g2, h2, hg2⟩ := groups hyc
  have e1 : g1 = "GROUP5" := hg1.mpr (by rw [← hxh, ← hxi]; exact hei)
  have e2 : g2 ≠ "GROUP5" := fun h => hbg (by rw [← her, hyr, hyh]; exact hg2.mp h)
  have := session_not_protects _ _ x.2.2 y.2.2 g1 g2 h1 h2 (by rw [e1]; exact fun h => e2 h.symm)
  rw [hs] at hprot
  rw [this] at hprot
  exact Bool.false_ne_true hprot

end Company
