import spec.Model

/-! See NOTES.md. -/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem NameMap_find_mem {α} {m : NameMap α} {k : String} {v : α} (h : m.find? k = some v) :
    ∃ n, (n, v) ∈ m := by
  unfold NameMap.find? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨n, w⟩, h1, rfl⟩ := h
  exact ⟨n, Array.mem_of_find?_eq_some h1⟩

theorem responderPolicy_mem {rc : Configuration} {r : IpsecPeerConfig} {ip : Ip} {p : IkePhase1Policy}
    (h : responderPolicy rc r ip = some p) : ∃ n, (n, p) ∈ rc.ikePhase1Policies := by
  unfold responderPolicy at h
  split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact NameMap_find_mem h
  · have := Array.mem_of_find?_eq_some h
    simp only [Array.mem_filterMap] at this
    obtain ⟨_, _, h⟩ := this
    exact NameMap_find_mem h

theorem session_keys {ic rc : Configuration} {i r : IpsecPeerConfig}
    (h : (session ic rc i r).keyMatches = true) :
    ∃ ip ∈ ic.ikePhase1Policies, ∃ rp ∈ rc.ikePhase1Policies, ∃ a b,
      ip.2.ikePhase1Key = some a ∧ rp.2.ikePhase1Key = some b ∧ keysMatch a b = true := by
  unfold session at h
  simp only [Id.run] at h
  split at h
  · rename_i iPolicyName _
    split at h
    · rename_i _ iPolicy rPolicy h2
      simp only [Prod.mk.injEq] at h2
      obtain ⟨h2, h3⟩ := h2
      simp only [Option.bind_eq_some_iff] at h2
      obtain ⟨_, _, h2⟩ := h2
      obtain ⟨n1, hn1⟩ := NameMap_find_mem h2
      obtain ⟨n2, hn2⟩ := responderPolicy_mem h3
      refine ⟨_, hn1, _, hn2, ?_⟩
      cases ha : iPolicy.ikePhase1Key <;> cases hb : rPolicy.ikePhase1Key <;>
        simp [ha, hb] at h
      all_goals ((repeat' split at h) <;> simp_all)
    · simp at h
  · simp at h

theorem mem_peers {configs : Array Configuration} {x : PeerId × Configuration × IpsecPeerConfig}
    (h : x ∈ peers configs) : x.2.1 ∈ configs ∧ x.1.host = x.2.1.hostname := by
  unfold peers at h
  simp only [Array.mem_flatMap, Array.mem_map] at h
  obtain ⟨c, hc, ⟨n, p⟩, _, rfl⟩ := h
  exact ⟨hc, rfl⟩

theorem edge_keys {configs : Array Configuration} {e : Edge} (he : e ∈ topology configs)
    (hp : e.session.protects = true) :
    ∃ ic ∈ configs, ∃ rc ∈ configs, ic.hostname = e.initiator.host ∧ rc.hostname = e.responder.host ∧
    ∃ ip ∈ ic.ikePhase1Policies, ∃ rp ∈ rc.ikePhase1Policies, ∃ a b,
      ip.2.ikePhase1Key = some a ∧ rp.2.ikePhase1Key = some b ∧ keysMatch a b = true := by
  unfold topology at he
  simp only [Array.mem_flatMap] at he
  obtain ⟨⟨iId, ic, i⟩, hi, he⟩ := he
  split at he
  · simp only [Array.mem_map, Array.mem_filter] at he
    obtain ⟨⟨rId, rc, r⟩, ⟨hr, _⟩, rfl⟩ := he
    have hk : (session ic rc i r).keyMatches = true := by
      unfold Session.protects Session.established at hp
      cases h1 : (session ic rc i r).keyMatches <;> simp_all
    obtain ⟨h1, h2⟩ := mem_peers hi
    obtain ⟨h3, h4⟩ := mem_peers hr
    exact ⟨ic, h1, rc, h3, h2.symm, h4.symm, session_keys hk⟩
  · simp at he

theorem list_sep {c : Char} : ∀ {l1 l2 r1 r2 : List Char}, c ∉ l1 → c ∉ l2 →
    l1 ++ c :: r1 = l2 ++ c :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, h => by simpa using h
  | [], d :: l2, _, _, _, h2, h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h2
  | d :: l1, [], _, _, h1, _, h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h1
  | d :: l1, e :: l2, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have := list_sep (fun hm => h1 (List.mem_cons_of_mem _ hm))
      (fun hm => h2 (List.mem_cons_of_mem _ hm)) h.2
    exact ⟨by rw [h.1, this.1], this.2⟩

theorem dash_not_digit (n : Nat) : '-' ∉ Nat.toDigits 10 n := by
  intro h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

theorem digits_sep {a b : Nat} {x y : List Char}
    (h : Nat.toDigits 10 a ++ '-' :: x = Nat.toDigits 10 b ++ '-' :: y) : a = b ∧ x = y := by
  have := list_sep (dash_not_digit a) (dash_not_digit b) h
  refine ⟨?_, this.2⟩
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), this.1]

theorem innerName_inj {s l s' l' : Nat} (h : innerName s l = innerName s' l') : s = s' ∧ l = l' := by
  have h := congrArg String.toList h
  unfold innerName at h
  simp [String.toList_append, toString] at h
  have := digits_sep h
  refine ⟨this.1, ?_⟩
  rw [← Nat.ofDigitChars_ten_toDigits (n := l), ← Nat.ofDigitChars_ten_toDigits (n := l'), this.2]

theorem outerName_ne {s s' l : Nat} : outerName s ≠ innerName s' l := by
  intro h
  have h := congrArg String.toList h
  unfold innerName outerName at h
  simp [String.toList_append, toString] at h

theorem key_inj {s l t s' l' t' : Nat} (h : s!"level{l}-{s}-{t}" = s!"level{l'}-{s'}-{t'}") : s = s' := by
  have h := congrArg String.toList h
  simp [String.toList_append, toString] at h
  have h := (digits_sep h).2
  exact (digits_sep h).1

theorem gateway_hostname {h a p ps} : (gateway h a p ps).hostname = h := rfl

theorem gateway_policies {h a p ps} {x : String × IkePhase1Policy}
    (hx : x ∈ (gateway h a p ps).ikePhase1Policies) : ∃ q ∈ ps, x.2 = ikePolicy q.2 := by
  simp only [gateway, List.mem_toArray, List.mem_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨q, hq, rfl⟩

theorem inner_policy_key {S L s l : Nat} {c : Configuration} (hc : c ∈ configs S L)
    (hn : c.hostname = innerName s l) {x : String × IkePhase1Policy} (hx : x ∈ c.ikePhase1Policies) :
    ∃ (k : IkePhase1Key) (t : Nat), x.2.ikePhase1Key = some k ∧ k.keyType = "PRE_SHARED_KEY_UNENCRYPTED" ∧
      k.keyHash = some s!"level{l}-{s}-{t}" := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map] at hc
  obtain ⟨s', _, hc⟩ := hc
  rcases hc with rfl | ⟨l', _, rfl⟩
  · exact absurd hn outerName_ne
  · obtain ⟨rfl, rfl⟩ := innerName_inj hn
    obtain ⟨q, hq, hx⟩ := gateway_policies hx
    simp only [List.mem_map] at hq
    obtain ⟨t, _, rfl⟩ := hq
    exact ⟨_, t, by rw [hx]; rfl, rfl, rfl⟩

theorem keysMatch_unenc {a b : IkePhase1Key} {x y : String}
    (ha : a.keyType = "PRE_SHARED_KEY_UNENCRYPTED") (hb : b.keyType = "PRE_SHARED_KEY_UNENCRYPTED")
    (hx : a.keyHash = some x) (hy : b.keyHash = some y) (h : keysMatch a b = true) : x = y := by
  unfold keysMatch at h
  simp [ha, hb, hx, hy] at h
  exact h

theorem no_same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) (h' : 1 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro hall
  have ha : ({ gateway := innerName 1 1, site := 1, level := 1 } : InnerNetwork Nat Nat) ∈
      innerNetworks sites levels := by
    simp only [innerNetworks, numbers, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨1, ⟨0, by omega, rfl⟩, 1, ⟨0, by omega, rfl⟩, rfl⟩
  obtain ⟨b, hb, hsite, hlevel, e, he, f, hf, h1, h2, _, _, hp, _⟩ := hall _ ha
  have hbg : b.gateway = innerName b.site b.level := by
    simp only [innerNetworks, List.mem_flatMap, List.mem_map] at hb
    obtain ⟨_, _, _, _, rfl⟩ := hb
    rfl
  obtain ⟨ic, hic, rc, hrc, hn1, hn2, ip, hip, rp, hrp, ka, kb, hka, hkb, hk⟩ := edge_keys he hp
  obtain ⟨ka', t, hka', hta, hha⟩ := inner_policy_key hic (hn1.trans h1) hip
  obtain ⟨kb', t', hkb', htb, hhb⟩ := inner_policy_key hrc (hn2.trans (h2.trans hbg)) hrp
  rw [hka] at hka'; cases hka'
  rw [hkb] at hkb'; cases hkb'
  exact hsite (key_inj (keysMatch_unenc hta htb hha hhb hk)).symm

end Company
