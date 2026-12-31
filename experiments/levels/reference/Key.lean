import solution.Edges

/-! The reference proof for the fault `key`: every key of a gateway starts with its own site. -/

namespace Company.Reference

open LeanBatfish Ipsec

theorem inner_of_name {S L s l : Nat} {c : Configuration} (h : c ∈ configs S L) (hn : c.hostname = innerName s l) :
    c = innerGateway S s l := by
  rcases mem_configs h with ⟨t, rfl⟩ | ⟨t, m, rfl⟩
  · exact absurd hn outerName_ne
  · obtain ⟨rfl, rfl⟩ := innerName_inj (s := t) (l := m) hn; rfl

theorem key_of_policy {S s l : Nat} {k : String} {p : IkePhase1Policy} {a : IkePhase1Key}
    (h : (k, p) ∈ (innerGateway S s l).ikePhase1Policies) (ha : p.ikePhase1Key = some a) :
    a.keyType = "PRE_SHARED_KEY_UNENCRYPTED" ∧ ∃ t : Nat, a.keyHash = some s!"level{l}-{s}-{t}" := by
  simp only [innerGateway, gateway, List.map_map, List.mem_toArray, List.mem_map] at h
  obtain ⟨t, _, h⟩ := h
  simp only [Function.comp, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  simp only [ikePolicy, preSharedKey, Option.some.injEq] at ha
  subst ha
  exact ⟨rfl, t, rfl⟩

theorem no_same_level_tunnels (S L : Nat) (h : 2 ≤ S) (h' : 1 ≤ L) :
    ¬ SameLevelTunnels (configs S L) (innerNetworks S L) := by
  intro H
  obtain ⟨b, hb, hs, hl, e, he, f, _, h1, h2, _, _, hp, _⟩ := H ⟨innerName 1 1, 1, 1⟩ (by
    simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨1, mem_numbers.mpr (by omega), 1, mem_numbers.mpr (by omega), rfl⟩)
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨t, _, l, _, rfl⟩ := hb
  obtain rfl : l = 1 := hl
  obtain ⟨ic, hic, rc, hrc, n, i, m, r, _, hr, rfl⟩ := edge_ends he
  obtain rfl := inner_of_name hic h1
  obtain rfl := inner_of_name hrc h2
  have hk : ∃ d p, r.kind = .static d p := by
    simp only [innerGateway, gateway, List.map_map, List.mem_toArray, List.mem_map] at hr
    obtain ⟨u, _, hr⟩ := hr
    simp only [Function.comp, Prod.mk.injEq] at hr
    obtain ⟨_, rfl⟩ := hr
    exact ⟨_, _, rfl⟩
  obtain ⟨_, _, _, _, a, b, hp, hq, ha, hb, hab⟩ := keys_of_protects hk hp
  obtain ⟨ta, u, hu⟩ := key_of_policy hp ha
  obtain ⟨tb, v, hv⟩ := key_of_policy hq hb
  simp only [keysMatch, hu, hv, ta, tb, beq_self_eq_true, Bool.and_self, if_true, beq_iff_eq] at hab
  have hab := congrArg String.toList hab
  simp only [toString, String.toList_append] at hab
  have := split_dash (a := 1) (b := t) (x := u.repr.toList) (y := v.repr.toList) (by simpa using hab)
  exact hs this.1.symm

end Company.Reference
