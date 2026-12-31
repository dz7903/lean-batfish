import solution.Check

namespace Company

open LeanBatfish LeanBatfish.Ipsec Company.Check

/-- Some peer of the inner gateway `(s, l)` is at another site and the same level, and the
tunnel between them is set up. -/
def checkGw (s l : Nat) : Bool :=
  (peersOf s l).any fun (t, m) =>
    m == l && t != s && (numbers sites).contains t && checkPair (innerGateway s l) (innerGateway t m)

theorem checkGw_all : ∀ s ∈ numbers sites, ∀ l ∈ numbers levels, checkGw s l = true := by
  native_decide

theorem innerGateway_mem {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway s l ∈ configs := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)⟩

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  unfold innerNetworks at ha
  rw [List.mem_flatMap] at ha
  obtain ⟨s, hs, ha⟩ := ha
  rw [List.mem_map] at ha
  obtain ⟨l, hl, rfl⟩ := ha
  have h := checkGw_all s hs l hl
  unfold checkGw at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨t, m⟩, _, h⟩ := h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨rfl, hts⟩, ht⟩, hp⟩ := h
  refine ⟨{ gateway := innerName t m, site := t, level := m }, ?_, hts, rfl, ?_⟩
  · unfold innerNetworks
    rw [List.mem_flatMap]
    exact ⟨t, ht, List.mem_map.2 ⟨m, hl, rfl⟩⟩
  · exact tunnelSetup_of_checkPair (innerGateway_mem hs hl) (innerGateway_mem ht hl) hp

end Company
