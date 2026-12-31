import spec.Model
import solution.Lemmas

namespace Company

open LeanBatfish.Ipsec

/-- The inner gateways' pre-shared keys do not match (`level{l}-{s}-{t}` against
`level{l}-{t}-{s}`), so the inner gateway `i1-1` has no tunnel set up. -/
theorem no_same_level_tunnels (sites levels : Nat) (h : 2 ≤ sites) (h' : 1 ≤ levels) :
    ¬ SameLevelTunnels (configs sites levels) (innerNetworks sites levels) := by
  intro H
  have ha : (⟨innerName 1 1, 1, 1⟩ : InnerNetwork Nat Nat) ∈ innerNetworks sites levels := by
    simp [innerNetworks, numbers]
    exact ⟨1, ⟨0, by omega, rfl⟩, 0, by omega, rfl, rfl, rfl⟩
  obtain ⟨b, hb, hsite, _, e, he, f, _, hi, hr, _, _, hp, _⟩ := H _ ha
  simp [innerNetworks, numbers] at hb
  obtain ⟨t, _, l, _, rfl⟩ := hb
  simp only at hsite hi hr
  have hkm : e.session.keyMatches = true := by
    simp only [Session.protects, Session.established] at hp
    cases hk : e.session.keyMatches <;> simp [hk] at hp
    rfl
  obtain ⟨ic, hic, rc, hrc, i, r, h1, h2, hs⟩ := topology_mem he
  rw [hs] at hkm
  obtain ⟨_, _, _, _, a, b, hv, hv', ha', hb', hm⟩ := session_keys hkm
  rcases config_key hic hv ha' with ⟨s, ho⟩ | ⟨s1, l1, t1, hn1, ht1, hh1⟩
  · exact outer_ne_inner (ho.symm.trans (h1.symm.trans hi))
  rcases config_key hrc hv' hb' with ⟨s, ho⟩ | ⟨s2, l2, t2, hn2, ht2, hh2⟩
  · exact outer_ne_inner (ho.symm.trans (h2.symm.trans hr))
  simp [keysMatch, ht1, ht2, hh1, hh2] at hm
  have e0 := levelKey_inj hm
  have e1 := innerName_inj (hn1.symm.trans (h1.symm.trans hi))
  have e2 := innerName_inj (hn2.symm.trans (h2.symm.trans hr))
  omega

end Company
