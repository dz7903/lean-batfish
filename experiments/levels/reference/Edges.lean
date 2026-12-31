import spec.Model
import Std.Data.String.ToNat

/-! What our proofs about networks with a fault share: what an edge of the topology is made of, and
that the names of the gateways differ. Copied to `solution/Edges.lean`; never given to agents. -/

namespace Company.Reference

open LeanBatfish Ipsec

/-- An edge joins two ends of the network. -/
theorem edge_ends {configs : Array Configuration} {e : Edge} (h : e ∈ topology configs) :
    ∃ ic ∈ configs, ∃ rc ∈ configs, ∃ n i m r, (n, i) ∈ ic.ipsecPeerConfigs ∧ (m, r) ∈ rc.ipsecPeerConfigs ∧
      e = { initiator := ⟨ic.hostname, n⟩, responder := ⟨rc.hostname, m⟩, session := session ic rc i r } := by
  simp only [topology, Array.mem_flatMap] at h
  obtain ⟨⟨iId, ic, i⟩, hi, h⟩ := h
  split at h
  · simp only [Array.mem_map, Array.mem_filter] at h
    obtain ⟨⟨rId, rc, r⟩, ⟨hr, _⟩, rfl⟩ := h
    simp only [peers, Array.mem_flatMap, Array.mem_map, Prod.mk.injEq] at hi hr
    obtain ⟨c, hc, ⟨n, p⟩, hp, rfl, rfl, rfl⟩ := hi
    obtain ⟨d, hd, ⟨m, q⟩, hq, rfl, rfl, rfl⟩ := hr
    exact ⟨_, hc, _, hd, n, _, m, _, hp, hq, rfl⟩
  · simp at h

theorem mem_of_find {α : Type} {m : NameMap α} {k : String} {v : α} (h : m.find? k = some v) : ∃ k, (k, v) ∈ m := by
  simp only [NameMap.find?, Option.map_eq_some_iff] at h
  obtain ⟨⟨k', v'⟩, h, rfl⟩ := h
  exact ⟨k', Array.mem_of_find?_eq_some h⟩

/-- What a session that encrypts went through. -/
theorem steps_of_protects {ic rc : Configuration} {i r : IpsecPeerConfig} (h : (session ic rc i r).protects = true) :
    ∃ (n : Option String) (p q : IkePhase1Policy) (a b : IkePhase1Key), n.bind ic.ikePhase1Policies.find? = some p ∧ responderPolicy rc r i.localAddress = some q ∧
      (matchingIkeProposal ic rc p.ikePhase1Proposals q.ikePhase1Proposals).isSome = true ∧
      p.ikePhase1Key = some a ∧ q.ikePhase1Key = some b ∧ keysMatch a b = true := by
  cases hk : i.kind with
  | dynamic _ => simp [session, hk, Id.run, pure, Session.protects, Session.established] at h
  | static d n =>
    cases hp : n.bind ic.ikePhase1Policies.find? with
    | none => simp [session, hk, hp, Id.run, pure, Session.protects, Session.established] at h
    | some p =>
      cases hq : responderPolicy rc r i.localAddress with
      | none => simp [session, hk, hp, hq, Id.run, pure, Session.protects, Session.established] at h
      | some q =>
        cases hm : matchingIkeProposal ic rc p.ikePhase1Proposals q.ikePhase1Proposals with
        | none => simp [session, hk, hp, hq, hm, Id.run, pure, Session.protects, Session.established] at h
        | some m =>
          cases ha : p.ikePhase1Key with
          | none => simp [session, hk, hp, hq, hm, ha, Id.run, pure, Session.protects, Session.established] at h
          | some a =>
            cases hb : q.ikePhase1Key with
            | none => simp [session, hk, hp, hq, hm, ha, hb, Id.run, pure, Session.protects, Session.established] at h
            | some b =>
              cases hc : keysMatch a b with
              | false => simp [session, hk, hp, hq, hm, ha, hb, hc, Id.run, pure, Session.protects, Session.established] at h
              | true => exact ⟨n, p, q, a, b, hp, rfl, by simp [hm], ha, hb, hc⟩

/-- A session that encrypts has compatible proposals, one of each end. -/
theorem compatible_of_protects {ic rc : Configuration} {i r : IpsecPeerConfig} (h : (session ic rc i r).protects = true) :
    ∃ k a k' b, (k, a) ∈ ic.ikePhase1Proposals ∧ (k', b) ∈ rc.ikePhase1Proposals ∧ ikeCompatible a b = true := by
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := steps_of_protects h
  obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp h
  simp only [matchingIkeProposal] at h
  have h1 := Array.find?_some h
  have h2 := Array.mem_of_find?_eq_some h
  simp only [Array.any_eq_true', Array.mem_filterMap] at h1 h2
  obtain ⟨b, ⟨_, _, hb⟩, hab⟩ := h1
  obtain ⟨_, _, ha⟩ := h2
  obtain ⟨k, ha⟩ := mem_of_find ha
  obtain ⟨k', hb⟩ := mem_of_find hb
  exact ⟨k, a, k', b, ha, hb, hab⟩

/-- ... and matching keys, of one policy of each end, when the responder is static. -/
theorem keys_of_protects {ic rc : Configuration} {i r : IpsecPeerConfig} (hr : ∃ d p, r.kind = .static d p)
    (h : (session ic rc i r).protects = true) :
    ∃ k p k' q a b, (k, p) ∈ ic.ikePhase1Policies ∧ (k', q) ∈ rc.ikePhase1Policies ∧
      p.ikePhase1Key = some a ∧ q.ikePhase1Key = some b ∧ keysMatch a b = true := by
  obtain ⟨_, _, hr⟩ := hr
  obtain ⟨_, p, q, a, b, hp, hq, _, h⟩ := steps_of_protects h
  simp only [responderPolicy, hr] at hq
  obtain ⟨_, _, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨_, _, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨k, hp⟩ := mem_of_find hp
  obtain ⟨k', hq⟩ := mem_of_find hq
  exact ⟨k, p, k', q, a, b, hp, hq, h⟩

/-! ## Names -/

theorem dash_not_mem (n : Nat) : '-' ∉ n.repr.toList := fun hm => by
  have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by omega) (by omega) (by simpa [Nat.repr] using hm)
  simp [Char.isDigit] at this

/-- Two texts that start with a number and a dash: the numbers and the rests are equal. -/
theorem split_dash {a b : Nat} {x y : List Char} (h : a.repr.toList ++ '-' :: x = b.repr.toList ++ '-' :: y) :
    a = b ∧ x = y := by
  have : ∀ {u v x y : List Char}, '-' ∉ u → '-' ∉ v → u ++ '-' :: x = v ++ '-' :: y → u = v ∧ x = y := by
    intro u
    induction u with
    | nil => intro v x y _ hv h; cases v <;> simp_all
    | cons c u ih =>
      intro v x y hu hv h
      cases v with
      | nil => simp_all
      | cons d v =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := ih (by simp_all) (by simp_all) h.2
        exact ⟨by rw [h.1, h1], h2⟩
  obtain ⟨h1, h2⟩ := this (dash_not_mem a) (dash_not_mem b) h
  exact ⟨Nat.repr_injective (String.toList_inj.mp h1), h2⟩

theorem innerName_inj {s l t m : Nat} (h : innerName s l = innerName t m) : s = t ∧ l = m := by
  have h := congrArg String.toList h
  simp only [innerName, toString, String.toList_append] at h
  obtain ⟨h1, h2⟩ := split_dash (a := s) (b := t) (x := l.repr.toList) (y := m.repr.toList) (by simpa using h)
  exact ⟨h1, Nat.repr_injective (String.toList_inj.mp h2)⟩

theorem outerName_ne {t s l : Nat} : outerName t ≠ innerName s l := fun h => by
  have h := congrArg (fun x => x.toList.head?) h
  simp [outerName, innerName, toString, String.toList_append] at h

theorem mem_numbers {n k : Nat} : k ∈ numbers n ↔ 1 ≤ k ∧ k ≤ n := by
  simp only [numbers, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨a, h, rfl⟩; omega, fun h => ⟨k - 1, by omega, by omega⟩⟩

theorem mem_configs {S L : Nat} {c : Configuration} (h : c ∈ configs S L) :
    (∃ s, c = outerGateway S s) ∨ ∃ s l, c = innerGateway S s l := by
  simp only [configs, List.mem_toArray, List.mem_flatMap, List.mem_cons, List.mem_map] at h
  obtain ⟨s, _, h | ⟨l, _, h⟩⟩ := h
  · exact .inl ⟨s, h⟩
  · exact .inr ⟨s, l, h.symm⟩

end Company.Reference
