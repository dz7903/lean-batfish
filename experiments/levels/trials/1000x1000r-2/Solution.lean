import solution.Check

namespace Company

open LeanBatfish LeanBatfish.Ipsec

theorem allOk_eq_true : allOk = true := by native_decide

theorem mem_numbers {n t : Nat} (h1 : 1 ≤ t) (h2 : t ≤ n) : t ∈ numbers n := by
  unfold numbers
  simp only [List.mem_map, List.mem_range]
  exact ⟨t - 1, by omega, by omega⟩

theorem innerGateway_mem {s l : Nat} (hs : s ∈ numbers sites) (hl : l ∈ numbers levels) :
    innerGateway s l ∈ configs := by
  unfold configs
  rw [List.mem_toArray, List.mem_flatMap]
  exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hl)⟩

theorem innerGateway_hostname (s l : Nat) : (innerGateway s l).hostname = innerName s l := rfl

theorem same_level_tunnels :
    SameLevelTunnels configs innerNetworks := by
  intro a ha
  unfold innerNetworks at ha
  simp only [List.mem_flatMap, List.mem_map] at ha
  obtain ⟨s, hs, l, hl, rfl⟩ := ha
  have h := allOk_eq_true
  unfold allOk at h
  simp only [List.all_eq_true] at h
  have h := h s hs l hl
  unfold gatewayOk at h
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨t, m⟩, _, ⟨⟨⟨⟨hm, hts⟩, ht1⟩, ht2⟩, hc⟩⟩ := h
  have ht := mem_numbers ht1 ht2
  refine ⟨{ gateway := innerName t l, site := t, level := l }, ?_, hts, rfl, ?_⟩
  · simp only [innerNetworks, List.mem_flatMap, List.mem_map]
    exact ⟨t, ht, l, hl, rfl⟩
  · rw [← innerGateway_hostname, ← innerGateway_hostname]
    exact tunnelSetup_of_checkPair (innerGateway_mem hs hl) (innerGateway_mem ht hl) hc

end Company
