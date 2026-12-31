import solution.Edges

/-! The reference proof for the fault `group`: no end has a proposal in common with `i3-2`. -/

namespace Company.Reference

open LeanBatfish Ipsec

theorem proposals {S L : Nat} {c : Configuration} (h : c ∈ configs S L) :
    ∃ g, c.ikePhase1Proposals = #[("10", ike g)] ∧ (c.hostname = innerName 3 2 → g = "GROUP5") ∧
      (c.hostname ≠ innerName 3 2 → g = "GROUP14") := by
  rcases mem_configs h with ⟨s, rfl⟩ | ⟨s, l, rfl⟩
  · exact ⟨_, rfl, fun h => absurd h outerName_ne, fun _ => rfl⟩
  · refine ⟨innerGroup s l, rfl, fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, rfl⟩ := innerName_inj (s := s) (l := l) h; rfl
    · unfold innerGroup; split
      · rename_i hs; obtain ⟨rfl, rfl⟩ := hs; exact absurd rfl h
      · rfl

theorem no_same_level_tunnels (S L : Nat) (h : 3 ≤ S) (h' : 2 ≤ L) :
    ¬ SameLevelTunnels (configs S L) (innerNetworks S L) := by
  intro H
  obtain ⟨b, hb, hs, hl, e, he, f, _, h1, h2, _, _, hp, _⟩ := H ⟨innerName 3 2, 3, 2⟩ (by
    simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨3, mem_numbers.mpr (by omega), 2, mem_numbers.mpr (by omega), rfl⟩)
  simp only [innerNetworks, List.mem_flatMap, List.mem_map] at hb
  obtain ⟨t, _, l, _, rfl⟩ := hb
  obtain ⟨ic, hic, rc, hrc, n, i, m, r, _, _, rfl⟩ := edge_ends he
  obtain ⟨g, hg, hg1, _⟩ := proposals hic
  obtain ⟨g', hg', _, hg2⟩ := proposals hrc
  obtain ⟨_, a, _, b, ha, hb, hab⟩ := compatible_of_protects hp
  rw [hg] at ha; rw [hg'] at hb
  simp only [List.mem_toArray, List.mem_singleton, Prod.mk.injEq] at ha hb
  obtain ⟨_, rfl⟩ := ha; obtain ⟨_, rfl⟩ := hb
  rw [hg1 h1, hg2 (fun h => hs (innerName_inj (h2.symm.trans h)).1)] at hab
  exact absurd hab (by decide)

end Company.Reference
