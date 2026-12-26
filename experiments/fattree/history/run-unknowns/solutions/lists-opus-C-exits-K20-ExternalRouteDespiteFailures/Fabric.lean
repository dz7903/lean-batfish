import experiments.fattree.runs.trial.Defs2

/-! The cores' prefix list `FABRIC` permits no prefix outside the fabric's blocks: a fact about
prefixes, with the bit-vector reasoning done by the SMT solver. -/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model

theorem wild_imp (a w m nm q : UInt32)
    (h : ∀ b : BitVec 32, (b ||| m.toBitVec) = (w.toBitVec ||| m.toBitVec) → (b &&& nm.toBitVec) = q.toBitVec) :
    ((a ||| m) == (w ||| m)) = true → ((a &&& nm) == q) = true := by
  intro hw
  have hw' : a ||| m = w ||| m := by simpa using hw
  have := congrArg UInt32.toBitVec hw'
  simp only [UInt32.toBitVec_or] at this
  have h2 := h _ this
  simp only [beq_iff_eq]
  apply UInt32.toBitVec_inj.mp
  simpa [UInt32.toBitVec_and] using h2

theorem fabric_of_external {p : Prefix} (hp : FatTree.External p) : fabricList.permits p = false := by
  simp only [FatTree.External, FatTree.fabricBlocks, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  unfold RouteFilterList.permits
  have hnone : fabricList.lines.find? (fun line => line.ipWildcard.containsIp p.addr &&
      line.lengthRange.contains p.len) = none := by
    rw [Array.find?_eq_none]
    intro line hl
    simp only [fabricList, List.toArray, Array.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hl
    simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2 h3 h4
    rcases hl with rfl | rfl | rfl | rfl
    all_goals simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true, Bool.and_eq_false_iff]
    all_goals simp only [Prefix.make, Ip.ofOctets, netmask, Fin.le_def] at h1 h2 h3 h4
    all_goals simp at h1 h2 h3 h4
    all_goals
      generalize p.addr.bits = a at *
      generalize (p.len : Nat) = n at *
      rintro ⟨hw, hlo, hhi⟩
      simp only [beq_iff_eq] at hw
      have hw' := congrArg UInt32.toBitVec hw
      simp only [UInt32.toBitVec_or] at hw'
      first
      | (apply (h1.resolve_left (by omega)); apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and]; revert hw'; generalize a.toBitVec = b; intro hw'; crush)
      | (apply (h2.resolve_left (by omega)); apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and]; revert hw'; generalize a.toBitVec = b; intro hw'; crush)
      | (apply (h3.resolve_left (by omega)); apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and]; revert hw'; generalize a.toBitVec = b; intro hw'; crush)
      | (apply (h4.resolve_left (by omega)); apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and]; revert hw'; generalize a.toBitVec = b; intro hw'; crush)
  rw [hnone]

end FatTree.Exits.K20.Trial
