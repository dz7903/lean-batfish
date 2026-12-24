import experiments.fattree.runs.trial.Transfer

/-! Facts about good AS paths (`pathOkB`). -/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

theorem gB_mem : ∀ {L : List AsSet}, gB L = true → ∀ s ∈ L, ∀ a ∈ s.asns, dA a < L.length
  | [], _, s, hs, _, _ => by cases hs
  | t :: L, h, s, hs, a, ha => by
    simp only [gB, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨_, hall⟩, hL⟩ := h
    rcases List.mem_cons.mp hs with rfl | hs
    · have := hall a ha; simp only [List.length_cons]; omega
    · have := gB_mem hL s hs a ha; simp only [List.length_cons]; omega

theorem gB_length : ∀ {L : List AsSet}, gB L = true → (L.filter (!·.confederation)).length = L.length
  | [], _ => rfl
  | t :: L, h => by
    simp only [gB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hc, _⟩, hL⟩ := h
    simp [List.filter_cons, hc, gB_length hL]

theorem length_eq {p : AsPath} (h : gB p.toList = true) : AsPath.length p = p.size := by
  unfold AsPath.length
  rw [Array.size_eq_length_toList, Array.toList_filter, gB_length h, Array.length_toList]

theorem pathOk_prepend {dk dv a : Nat} {p : AsPath} (h : pathOkB dk p = true) (ha : dA a = dk)
    (hd : dv ≤ dk + 1) (h0 : dk = 0 → a = e00As) :
    pathOkB dv (#[AsSet.single a] ++ p) = true := by
  simp only [pathOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
    Array.any_eq_true] at h ⊢
  obtain ⟨⟨hg, hs⟩, he⟩ := h
  refine ⟨⟨?_, ?_⟩, Or.inr ?_⟩
  · simp only [Array.toList_append, List.cons_append, List.nil_append, gB, AsSet.single,
      Bool.not_false, Bool.true_and, Array.all_eq_true', hg, Bool.and_true]
    simp [Array.length_toList, ha, hs]
  · simp only [Array.size_append]; simp [AsSet.single]; omega
  · rcases he with he | ⟨i, hi, hc⟩
    · have : dk = 0 := by omega
      refine ⟨0, by simp; omega, ?_⟩
      simp [AsSet.single, h0 this]
    · refine ⟨i + 1, by simp; omega, ?_⟩
      simpa [Array.getElem_append, AsSet.single] using hc

theorem pathOk_noLoop {dk b : Nat} {p : AsPath} (h : pathOkB dk p = true) (hs : p.size = dk)
    (hb : dA b = dk + 1) : Bgp.AsPath.containsAs p b = false := by
  simp only [pathOkB, Bool.and_eq_true] at h
  obtain ⟨⟨hg, _⟩, _⟩ := h
  unfold Bgp.AsPath.containsAs
  rw [Bool.eq_false_iff]
  intro hc
  rw [Array.any_eq_true] at hc
  obtain ⟨i, hi, hc⟩ := hc
  have hmem : p[i] ∈ p.toList := by simp
  have := gB_mem hg _ hmem b (by simpa [Bgp.AsSet.contains] using hc)
  simp [Array.length_toList] at this
  omega

theorem pathOk_e00 {d : Nat} {p : AsPath} (h : pathOkB d p = true) (hd : 1 ≤ d) :
    Bgp.AsPath.containsAs p e00As = true := by
  simp only [pathOkB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨_, hs⟩, he⟩ := h
  rcases he with he | he
  · omega
  · unfold Bgp.AsPath.containsAs
    simpa [Bgp.AsSet.contains] using he

end FatTree.Plain.K20.Proof
