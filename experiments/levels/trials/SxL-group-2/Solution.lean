import spec.Model

/-!
# The company's network does not have `SameLevelTunnels`

The inner gateway `i3-2` proposes Diffie–Hellman group `GROUP5` in IKE phase 1; every other
gateway proposes `GROUP14`. IKE proposals are compatible only with equal groups, so no session
that `i3-2` initiates toward another device is established, and `i3-2` has no tunnel set up.
-/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-! ## Names -/

theorem toList_i : (toString "i").toList = ['i'] := by simp [toString]
theorem toList_dash : (toString "-").toList = ['-'] := by simp [toString]
theorem toList_o : (toString "o").toList = ['o'] := by simp [toString]

theorem dash_not_mem (n : Nat) : '-' ∉ Nat.toDigits 10 n := by
  intro h
  simpa using Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

theorem split_dash : ∀ (a a' b b' : List Char), '-' ∉ a → '-' ∉ a' →
    a ++ '-' :: b = a' ++ '-' :: b' → a = a' ∧ b = b'
  | [], [], b, b', _, _, h => by simpa using h
  | [], c :: a', b, b', _, h', h => by
    simp at h; obtain ⟨rfl, -⟩ := h; simp at h'
  | c :: a, [], b, b', h, _, h' => by
    simp at h'; obtain ⟨rfl, -⟩ := h'; simp at h
  | c :: a, c' :: a', b, b', h, h', h'' => by
    simp at h''; obtain ⟨rfl, h''⟩ := h''
    simp at h h'
    have := split_dash a a' b b' h.2 h'.2 h''
    simp [this]

theorem digits_inj {m n : Nat} (h : Nat.toDigits 10 m = Nat.toDigits 10 n) : m = n := by
  rw [← Nat.ofDigitChars_ten_toDigits (n := m), h, Nat.ofDigitChars_ten_toDigits]

theorem innerName_inj {s l s' l' : Nat} (h : innerName s l = innerName s' l') : s = s' ∧ l = l' := by
  have h := congrArg String.toList h
  simp [innerName, toList_i, toList_dash] at h
  have := split_dash _ _ _ _ (dash_not_mem s) (dash_not_mem s') h
  exact ⟨digits_inj this.1, digits_inj this.2⟩

theorem outerName_ne (s s' l' : Nat) : outerName s ≠ innerName s' l' := by
  intro h
  have h := congrArg String.toList h
  simp [innerName, outerName, toList_i, toList_dash, toList_o] at h

/-! ## The IKE proposals of the gateways -/

/-- The Diffie–Hellman group of a gateway, from its hostname. -/
def groupOf (host : String) : String := if host = innerName 3 2 then "GROUP5" else "GROUP14"

theorem proposals_of_mem {sites levels : Nat} {c : Configuration} (hc : c ∈ configs sites levels) :
    c.ikePhase1Proposals = #[("10", ike (groupOf c.hostname))] := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map] at hc
  obtain ⟨s, -, hc⟩ := hc
  rcases hc with rfl | ⟨l, -, rfl⟩
  · simp [outerGateway, gateway, groupOf, outerName_ne]
  · simp only [innerGateway, gateway, groupOf, innerGroup]
    by_cases h : s = 3 ∧ l = 2
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : innerName s l ≠ innerName 3 2 := fun h' => h (innerName_inj h')
      simp [h, h']

/-! ## Sessions -/

theorem edge_of_mem {configs : Array Configuration} {e : Edge} (he : e ∈ topology configs) :
    ∃ ic ∈ configs, ∃ rc ∈ configs, ∃ i r, e.initiator.host = ic.hostname ∧
      e.responder.host = rc.hostname ∧ e.session = session ic rc i r := by
  unfold topology at he
  simp only [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hi, he⟩ := he
  split at he
  · simp only [Array.mem_map, Array.mem_filter] at he
    obtain ⟨⟨rId, rc, r⟩, ⟨hr, -⟩, rfl⟩ := he
    simp only [peers, Array.mem_flatMap, Array.mem_map] at hi hr
    obtain ⟨c, hc, ⟨n, p⟩, -, hp⟩ := hi
    obtain ⟨c', hc', ⟨n', p'⟩, -, hp'⟩ := hr
    simp at hp hp'
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    exact ⟨_, hc, _, hc', _, _, rfl, rfl, rfl⟩
  · simp at he

theorem ike_of_protects {ic rc : Configuration} {i r : IpsecPeerConfig}
    (h : (session ic rc i r).protects = true) :
    ∃ m t, (matchingIkeProposal ic rc m t).isSome = true := by
  unfold session at h
  simp only [Id.run] at h
  split at h
  · split at h
    · rename_i iPolicy rPolicy _
      refine ⟨iPolicy.ikePhase1Proposals, rPolicy.ikePhase1Proposals, ?_⟩
      cases hM : matchingIkeProposal ic rc iPolicy.ikePhase1Proposals rPolicy.ikePhase1Proposals
      · simp [hM, Session.protects, Session.established] at h
        repeat' split at h
        all_goals simp_all
      · rfl
    · simp [Session.protects, Session.established] at h
  · simp [Session.protects, Session.established] at h

theorem find_single {α} {k n : String} {P x : α} (h : NameMap.find? #[(k, P)] n = some x) : x = P := by
  simp only [NameMap.find?, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, y⟩, hy, rfl⟩ := h
  have := Array.mem_of_find?_eq_some hy
  simp at this
  exact this.2

theorem compat_of_matching {ic rc : Configuration} {P Q : IkePhase1Proposal} {m t : Array String}
    (hi : ic.ikePhase1Proposals = #[("10", P)]) (hr : rc.ikePhase1Proposals = #[("10", Q)])
    (h : (matchingIkeProposal ic rc m t).isSome = true) : ikeCompatible P Q = true := by
  unfold matchingIkeProposal at h
  simp only [Option.isSome_iff_exists] at h
  obtain ⟨x, hx⟩ := h
  have hmem := Array.mem_of_find?_eq_some hx
  have hp := Array.find?_some hx
  rw [Array.any_eq_true'] at hp
  obtain ⟨y, hy, hc⟩ := hp
  simp only [Array.mem_filterMap, hi, hr] at hmem hy
  obtain ⟨_, -, hx'⟩ := hmem
  obtain ⟨_, -, hy'⟩ := hy
  rw [find_single hx', find_single hy'] at hc
  exact hc

theorem group_eq_of_compat {g g' : String} (h : ikeCompatible (ike g) (ike g') = true) : g = g' := by
  simpa [ikeCompatible, ike] using h

/-! ## The theorem -/

theorem no_same_level_tunnels (sites levels : Nat) (h : 3 ≤ sites) (h' : 2 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro H
  have ha : ({ gateway := innerName 3 2, site := 3, level := 2 } : InnerNetwork Nat Nat) ∈
      innerNetworks sites levels := by
    simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨3, ⟨2, by omega, rfl⟩, 2, ⟨1, by omega, rfl⟩, rfl⟩
  obtain ⟨b, hb, hsite, -, e, he, f, -, h1, h2, -, -, hp, -⟩ := H _ ha
  obtain ⟨ic, hic, rc, hrc, i, r, hi, hr, hs⟩ := edge_of_mem he
  rw [hs] at hp
  obtain ⟨m, t, hm⟩ := ike_of_protects hp
  have hg := group_eq_of_compat (compat_of_matching (proposals_of_mem hic) (proposals_of_mem hrc) hm)
  simp only at h1 h2
  rw [← hi, h1, ← hr, h2] at hg
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range] at hb
  obtain ⟨s, -, l, -, rfl⟩ := hb
  by_cases hn : innerName s l = innerName 3 2
  · exact hsite (innerName_inj hn).1
  · simp [groupOf, hn] at hg

end Company
