import spec.Model

/-! Lemmas for `Company.no_same_level_tunnels`. -/

open LeanBatfish LeanBatfish.Ipsec Company

theorem ts (x : String) : toString x = x := rfl

theorem digits_no_dash {n : Nat} : '-' ∉ Nat.toDigits 10 n := fun h => by
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

theorem split_eq {c : Char} : ∀ {a b r s : List Char}, c ∉ a → c ∉ b →
    a ++ c :: r = b ++ c :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => by simpa using h
  | [], x :: b, _, _, _, hb, h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) hb
  | x :: a, [], _, _, ha, _, h => by
    simp at h; exact absurd (h.1 ▸ List.mem_cons_self) ha
  | x :: a, y :: b, r, s, ha, hb, h => by
    simp at h; obtain ⟨rfl, h⟩ := h
    have := split_eq (by simp_all) (by simp_all) h
    simp [this]

theorem toDigits_inj (a : Nat) : ∀ b, Nat.toDigits 10 a = Nat.toDigits 10 b → a = b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro b h
  rw [Nat.toDigits_eq_ite (n := a) (by decide), Nat.toDigits_eq_ite (n := b) (by decide)] at h
  split at h <;> split at h
  · have := congrArg Char.toNat (List.cons.inj h).1
    rw [Nat.toNat_digitChar_of_lt_ten (by assumption), Nat.toNat_digitChar_of_lt_ten (by assumption)] at this
    omega
  · have := congrArg List.length h
    have := List.length_pos_iff.mpr (@Nat.toDigits_ne_nil (b / 10) 10)
    simp at *
  · have := congrArg List.length h
    have := List.length_pos_iff.mpr (@Nat.toDigits_ne_nil (a / 10) 10)
    simp at *
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    have e1 := ih (a / 10) (by omega) _ h1
    have := congrArg Char.toNat (List.cons.inj h2).1
    rw [Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide)),
      Nat.toNat_digitChar_of_lt_ten (Nat.mod_lt _ (by decide))] at this
    omega

theorem innerName_inj {s l s' l' : Nat} (h : innerName s l = innerName s' l') : s = s' := by
  have := congrArg String.toList h
  simp [innerName, String.toList_append, Nat.toList_repr] at this
  exact toDigits_inj _ _ (split_eq digits_no_dash digits_no_dash this).1

theorem outer_ne_inner {s s' l' : Nat} : outerName s ≠ innerName s' l' := fun h => by
  have := congrArg String.toList h
  simp [innerName, outerName, String.toList_append, Nat.toList_repr, ts] at this

theorem levelKey_inj {l s t l' s' t' : Nat} (h : s!"level{l}-{s}-{t}" = s!"level{l'}-{s'}-{t'}") :
    s = s' := by
  have := congrArg String.toList h
  simp [String.toList_append, Nat.toList_repr] at this
  have := (split_eq digits_no_dash digits_no_dash this).2
  exact toDigits_inj _ _ (split_eq digits_no_dash digits_no_dash this).1

theorem NameMap.mem_of_find? {α} {m : NameMap α} {n : String} {v : α} (h : m.find? n = some v) :
    ∃ k, (k, v) ∈ m := by
  unfold NameMap.find? at h
  cases h' : Array.find? (fun (p : String × α) => p.1 == n) m with
  | none => simp [h'] at h
  | some p =>
    simp [h'] at h
    exact ⟨p.1, h ▸ Array.mem_of_find?_eq_some h'⟩

theorem responderPolicy_mem {rc : Configuration} {r : IpsecPeerConfig} {ip : Ip} {p : IkePhase1Policy}
    (h : responderPolicy rc r ip = some p) : ∃ k, (k, p) ∈ rc.ikePhase1Policies := by
  unfold responderPolicy at h
  split at h
  · cases hn : ‹Option String› with
    | none => simp [hn] at h
    | some n => simp [hn] at h; exact NameMap.mem_of_find? h
  · have := Array.mem_of_find?_eq_some h
    simp only [Array.mem_filterMap] at this
    obtain ⟨n, _, hn⟩ := this
    exact NameMap.mem_of_find? hn

theorem session_keys {ic rc : Configuration} {i r : IpsecPeerConfig}
    (h : (session ic rc i r).keyMatches = true) :
    ∃ k v k' v' a b, (k, v) ∈ ic.ikePhase1Policies ∧ (k', v') ∈ rc.ikePhase1Policies ∧
      v.ikePhase1Key = some a ∧ v'.ikePhase1Key = some b ∧ keysMatch a b = true := by
  unfold session at h
  simp only [Id.run] at h
  split at h
  case h_2 => simp [pure] at h
  next _ iName _ =>
  split at h
  next iPolicy rPolicy heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    obtain ⟨k', hk'⟩ := responderPolicy_mem h2
    cases iName with
    | none => simp at h1
    | some n =>
    simp only [Option.bind_some] at h1
    obtain ⟨k, hk⟩ := NameMap.mem_of_find? h1
    cases ha : iPolicy.ikePhase1Key <;> cases hb : rPolicy.ikePhase1Key <;> simp [ha, hb, pure] at h
    next a b =>
    cases hm : keysMatch a b
    · simp [hm] at h
    · exact ⟨k, _, k', _, a, b, hk, hk', ha, hb, hm⟩
  next => simp [pure] at h

theorem topology_mem {cs : Array Configuration} {e : Edge} (h : e ∈ topology cs) :
    ∃ ic ∈ cs, ∃ rc ∈ cs, ∃ i r, e.initiator.host = ic.hostname ∧ e.responder.host = rc.hostname ∧
      e.session = session ic rc i r := by
  simp only [topology, peers, Array.mem_flatMap, Array.mem_map] at h
  obtain ⟨⟨iId, ic, i⟩, ⟨c, hc, p, hp, heq⟩, he⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  split at he
  · simp only [Array.mem_map, Array.mem_filter, Array.mem_flatMap] at he
    obtain ⟨⟨rId, rc, r⟩, ⟨⟨c', hc', q, hq, heq'⟩, _⟩, rfl⟩ := he
    simp only [Prod.mk.injEq] at heq'
    obtain ⟨rfl, rfl, rfl⟩ := heq'
    exact ⟨c, hc, c', hc', _, _, rfl, rfl, rfl⟩
  · simp at he

theorem config_key {S L : Nat} {c : Configuration} (hc : c ∈ configs S L) {k : String}
    {v : IkePhase1Policy} {key : IkePhase1Key} (hp : (k, v) ∈ c.ikePhase1Policies)
    (hk : v.ikePhase1Key = some key) :
    (∃ s, c.hostname = outerName s) ∨ ∃ s l t : Nat, c.hostname = innerName s l ∧
      key.keyType = "PRE_SHARED_KEY_UNENCRYPTED" ∧ key.keyHash = some s!"level{l}-{s}-{t}" := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map] at hc
  obtain ⟨s, _, rfl | ⟨l, _, rfl⟩⟩ := hc
  · exact .inl ⟨s, rfl⟩
  · simp only [innerGateway, gateway, List.mem_toArray, List.mem_map] at hp
    obtain ⟨_, ⟨t, _, rfl⟩, hp⟩ := hp
    simp only [Prod.mk.injEq] at hp
    obtain ⟨_, rfl⟩ := hp
    simp only [ikePolicy, Option.some.injEq] at hk
    subst hk
    exact .inr ⟨s, l, t, rfl, rfl, rfl⟩
