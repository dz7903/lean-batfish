import experiments.fattree.runs.trial.Plan

/-!
# Prefix lists on prefixes of a class of destinations
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Company

theorem dis_bits (x ia ib ma mb : UInt32) (h1 : (x ||| ma) = (ia ||| ma)) (h2 : (x ||| mb) = (ib ||| mb)) :
    ((ia ^^^ ib) &&& ~~~ma &&& ~~~mb) = 0 := by
  apply UInt32.toBitVec_inj.mp
  ext i hi
  have h1' := congrArg (fun v : UInt32 => v.toBitVec[i]) h1
  have h2' := congrArg (fun v : UInt32 => v.toBitVec[i]) h2
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_xor,
    BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor, UInt32.toBitVec_zero,
    BitVec.getElem_zero] at h1' h2' ⊢
  revert h1' h2'
  generalize x.toBitVec[i] = a; generalize ia.toBitVec[i] = b; generalize ib.toBitVec[i] = c
  generalize ma.toBitVec[i] = m; generalize mb.toBitVec[i] = n
  cases a <;> cases b <;> cases c <;> cases m <;> cases n <;> simp

theorem class_mem {d : Nat} {p : Prefix} (hd : InDest d p) : (classRange d).mem p = true := by
  have := PrefixRange.toNetRange_mem (r := ⟨destBlock d, ⟨(destLengths d).1, (destLengths d).2⟩⟩) (n := p) (by
    simp only [PrefixRange.containsPrefix, SubRange.contains, hd.1, Bool.true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hd.2.1, hd.2.2⟩)
  exact this

theorem disjoint_mem {a b : NetRange} {n : Prefix} (hdis : disjointB a b = true) (ha : a.mem n = true) :
    b.mem n = false := by
  cases hb : b.mem n
  · rfl
  · exfalso
    simp only [NetRange.mem, IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at ha hb
    simp only [disjointB, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hdis
    rcases hdis with (h | h) | h
    · omega
    · omega
    · exact h (dis_bits _ _ _ _ _ ha.1 hb.1)

theorem rfl_sound {d : Nat} {p : Prefix} (hd : InDest d p) (l : RouteFilterList) (b : Bool)
    (h : rfExp d l = some b) : l.permits p = b := by
  unfold rfExp at h
  unfold RouteFilterList.permits
  have hm := class_mem hd
  rw [← Array.find?_toList]
  generalize l.lines.toList = ls at h
  induction ls with
  | nil => simp [predRfl] at h; simp [h]
  | cons x ls ih =>
    simp only [predRfl] at h
    split at h
    · rename_i hsub
      have := NetRange.mem_of_subset hm hsub
      simp only [NetRange.mem, lineRange] at this
      simp only [List.find?_cons, this]
      simpa using h
    · split at h
      · rename_i _ hdis
        have := disjoint_mem hdis hm
        simp only [NetRange.mem, lineRange] at this
        simp only [List.find?_cons, this]
        exact ih h
      · cases h

end Company.Policies.K4
