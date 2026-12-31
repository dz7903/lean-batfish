import spec.Model
namespace Company
open LeanBatfish LeanBatfish.Ipsec

theorem session_none {ic rc : Configuration} {i r : IpsecPeerConfig}
    (hI : ∀ x p, ic.ikePhase1Policies.find? x = some p → p.ikePhase1Proposals = #["10"])
    (hR : ∀ ip p, responderPolicy rc r ip = some p → p.ikePhase1Proposals = #["10"])
    (hM : matchingIkeProposal ic rc #["10"] #["10"] = none) :
    (session ic rc i r).protects = false := by
  unfold session
  simp only [Id.run]
  split
  · rename_i d pn heq
    cases hpn : pn with
    | none => rfl
    | some x =>
      simp only [Option.bind_some]
      cases h1 : ic.ikePhase1Policies.find? x with
      | none => rfl
      | some ip =>
        cases h2 : responderPolicy rc r i.localAddress with
        | none => rfl
        | some rp =>
          simp only [hI _ _ h1, hR _ _ h2, hM]
          rfl
  · rfl
theorem gw_policy {h a g prof peers x p} (hp : (gateway h a g prof peers).ikePhase1Policies.find? x = some p) :
    p.ikePhase1Proposals = #["10"] := by
  simp only [NameMap.find?, Option.map_eq_some_iff] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := Array.mem_of_find?_eq_some hq
  simp [gateway] at this
  obtain ⟨_, _, _, rfl⟩ := this
  rfl

theorem gw_match {h1 a1 g1 prof1 peers1 h2 a2 g2 prof2 peers2} (hg : g1 ≠ g2) :
    matchingIkeProposal (gateway h1 a1 g1 prof1 peers1) (gateway h2 a2 g2 prof2 peers2) #["10"] #["10"] = none := by
  simp [matchingIkeProposal, gateway, NameMap.find?, ikeCompatible, ike, hg]

theorem mem_topology {configs : Array Configuration} {e : Edge} (he : e ∈ topology configs) :
    ∃ iId ic i rId rc r, (iId, ic, i) ∈ peers configs ∧ (rId, rc, r) ∈ peers configs ∧
      e.initiator = iId ∧ e.responder = rId ∧ e.session = session ic rc i r := by
  unfold topology at he
  simp only [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hi, he⟩ := he
  split at he
  · simp only [Array.mem_map, Array.mem_filter] at he
    obtain ⟨⟨rId, rc, r⟩, ⟨hr, _⟩, rfl⟩ := he
    exact ⟨iId, ic, i, rId, rc, r, hi, hr, rfl, rfl, rfl⟩
  · simp at he

theorem mem_peers {configs : Array Configuration} {pid c p} (h : (pid, c, p) ∈ peers configs) :
    c ∈ configs ∧ pid.host = c.hostname ∧ ∃ n, (n, p) ∈ c.ipsecPeerConfigs := by
  unfold peers at h
  simp only [Array.mem_flatMap, Array.mem_map] at h
  obtain ⟨c', hc, ⟨n, p'⟩, hp, he⟩ := h
  cases he
  exact ⟨hc, rfl, n, hp⟩

theorem mem_configs {sites levels c} (h : c ∈ configs sites levels) :
    (∃ s, c = outerGateway sites s) ∨ (∃ s l, 1 ≤ l ∧ l ≤ levels ∧ c = innerGateway sites s l) := by
  simp [configs, numbers, List.mem_flatMap] at h
  obtain ⟨s, _, h | ⟨l, hl, rfl⟩⟩ := h
  · exact .inl ⟨_, h⟩
  · exact .inr ⟨_, _, by omega, by omega, rfl⟩

theorem a_mem {sites levels} (h : 3 ≤ sites) (h' : 2 ≤ levels) :
    ({ gateway := innerName 3 2, site := 3, level := 2 } : InnerNetwork Nat Nat) ∈ innerNetworks sites levels := by
  simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨3, ⟨2, by omega, rfl⟩, 2, ⟨1, by omega, rfl⟩, rfl⟩

theorem b_mem {sites levels b} (h : b ∈ innerNetworks sites levels) :
    b.gateway = innerName b.site b.level := by
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at h
  obtain ⟨s, _, l, _, rfl⟩ := h
  rfl
theorem digits_single {s : Nat} {c : Char} (h : Nat.toDigits 10 s = [c]) :
    s < 10 ∧ c = s.digitChar := by
  by_cases hs : s < 10
  · rw [Nat.toDigits_of_lt_base hs] at h
    cases h
    exact ⟨hs, rfl⟩
  · rw [Nat.toDigits_of_base_le (by decide) (by omega)] at h
    have h1 := congrArg List.length h
    have h2 := @Nat.length_toDigits_pos 10 (s / 10)
    simp only [List.length_append, List.length_cons, List.length_nil] at h1
    omega

theorem split_dash {A B : List Char} (hA : ∀ c ∈ A, c.isDigit) (c d : Char) (hc : c.isDigit)
    (h : A ++ '-' :: B = [c, '-', d]) : A = [c] ∧ B = [d] := by
  match A, h with
  | [], h => simp at h; obtain ⟨rfl, _⟩ := h; simp [Char.isDigit] at hc
  | [x], h => simp at h; simp [h]
  | x :: y :: A, h =>
    simp at h
    obtain ⟨_, rfl, _⟩ := h
    simp [Char.isDigit] at hA

theorem innerName_eq {s l : Nat} (h : innerName s l = innerName 3 2) : s = 3 ∧ l = 2 := by
  have h := congrArg String.toList h
  simp [innerName, Nat.toDigits_of_lt_base] at h
  have h3 : (toString "-").toList = ['-'] := rfl
  have d3 : Nat.digitChar 3 = '3' := rfl
  have d2 : Nat.digitChar 2 = '2' := rfl
  rw [h3, d3, d2] at h
  obtain ⟨hs, hl⟩ := split_dash (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    '3' '2' rfl h
  obtain ⟨hs1, hs2⟩ := digits_single hs
  obtain ⟨hl1, hl2⟩ := digits_single hl
  exact ⟨Nat.three_eq_digitChar.mp hs2, Nat.two_eq_digitChar.mp hl2⟩

theorem outerName_ne {s s' l : Nat} : outerName s ≠ innerName s' l := by
  intro h
  have h := congrArg (fun x => x.toList.head?) h
  simp [outerName, innerName] at h
  have ho : (toString "o").toList = ['o'] := rfl
  have hi : (toString "i").toList = ['i'] := rfl
  rw [ho, hi] at h
  simp at h

theorem gw_session {h1 a1 g1 prof1 peers1 h2 a2 g2 prof2 peers2 i r n} (hg : g1 ≠ g2)
    (hr : (n, r) ∈ (gateway h2 a2 g2 prof2 peers2).ipsecPeerConfigs) :
    (session (gateway h1 a1 g1 prof1 peers1) (gateway h2 a2 g2 prof2 peers2) i r).protects = false := by
  apply session_none (fun _ _ hp => gw_policy hp) _ (gw_match hg)
  intro ip p hp
  simp only [gateway, List.mem_toArray, List.mem_map] at hr
  obtain ⟨⟨m, q⟩, _, he⟩ := hr
  cases he
  exact gw_policy hp

theorem inner_session {sites s l s' l' i r n} (hg : innerGroup s l ≠ innerGroup s' l')
    (hr : (n, r) ∈ (innerGateway sites s' l').ipsecPeerConfigs) :
    (session (innerGateway sites s l) (innerGateway sites s' l') i r).protects = false :=
  gw_session hg hr

theorem no_same_level_tunnels (sites levels : Nat) (h : 3 ≤ sites) (h' : 2 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro hP
  obtain ⟨b, hb, hsite, -, e, he, f, -, h1, h2, -, -, hpe, -⟩ := hP _ (a_mem h h')
  obtain ⟨iId, ic, i, rId, rc, r, hi, hr, rfl, rfl, hs⟩ := mem_topology he
  obtain ⟨hic, hih, -⟩ := mem_peers hi
  obtain ⟨hrc, hrh, n, hrn⟩ := mem_peers hr
  rw [hs] at hpe
  have hbg := b_mem hb
  simp only at h1 h2 hsite
  rw [hih] at h1
  rw [hrh, hbg] at h2
  rcases mem_configs hic with ⟨s, rfl⟩ | ⟨s, l, -, -, rfl⟩
  · exact outerName_ne h1
  rcases mem_configs hrc with ⟨s', rfl⟩ | ⟨s', l', -, -, rfl⟩
  · exact outerName_ne h2
  obtain ⟨rfl, rfl⟩ := innerName_eq h1
  have hg : innerGroup 3 2 ≠ innerGroup s' l' := by
    intro hg
    by_cases hc : s' = 3 ∧ l' = 2
    · obtain ⟨rfl, rfl⟩ := hc
      exact hsite (innerName_eq (h2.symm.trans rfl)).1
    · simp [innerGroup, hc] at hg
  rw [inner_session hg hrn] at hpe
  exact Bool.false_ne_true hpe

end Company
