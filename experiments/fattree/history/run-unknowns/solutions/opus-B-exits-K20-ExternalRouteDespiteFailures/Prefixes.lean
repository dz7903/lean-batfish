import experiments.fattree.spec.Spec
import LeanBatfishLib

/-! # Route-filter lists inside the fabric reject external prefixes -/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Policy

theorem and_of_or_mask (x a m : UInt32) (h : (x ||| m) = (a ||| m)) (ha : a &&& m = 0) :
    (x &&& ~~~m) = a := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec h
  have h2 := congrArg UInt32.toBitVec ha
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) h1
  have e2 := congrArg (·.getLsbD i) h2
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
    decide_true, Bool.true_and] at *
  cases hx : x.toBitVec.getLsbD i <;> cases ha1 : a.toBitVec.getLsbD i <;>
    cases hm1 : m.toBitVec.getLsbD i <;> simp_all

theorem and_not_self (a m : UInt32) : (a &&& ~~~m) &&& m = 0 := by
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, UInt32.toBitVec_zero]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases a.toBitVec[i] <;> cases m.toBitVec[i] <;> simp

/-- The ranges of the fabric's blocks, with any longer length. -/
def fabricRanges : List NetRange := fabricBlocks.map fun q => NetRange.under q q.len 32

/-- Every permit line of the list is inside a block of the fabric. -/
def rflOk (l : RouteFilterList) : Bool :=
  l.permitRanges.all fun r => fabricRanges.any r.subset

theorem fabric_masks : ∀ q ∈ fabricBlocks, q.addr.bits &&& netmask q.len = q.addr.bits := by
  decide

theorem rfl_rejects {l : RouteFilterList} {p : Prefix} (hp : External p) (hl : rflOk l = true) :
    l.permits p = false := by
  cases h : l.permits p with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound h
    simp only [rflOk, List.all_eq_true, List.any_eq_true] at hl
    obtain ⟨k, hk, hs⟩ := hl r hr
    have hkm := NetRange.mem_of_subset hm hs
    simp only [fabricRanges, List.mem_map] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    have hext := hp q hq
    simp only [NetRange.mem, NetRange.under, IpWildcard.containsIp, IpWildcard.ofPrefix,
      IpWildcard.make, SubRange.contains, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkm
    obtain ⟨hw, hlo, _⟩ := hkm
    have hand := and_of_or_mask _ _ _ hw (and_not_self _ _)
    simp only [UInt32.not_not] at hand
    rw [fabric_masks q hq] at hand
    simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq] at hext
    rcases hext with h1 | h1
    · simp only [Nat.max_self, decide_eq_true_eq] at hlo; exact h1 (by omega)
    · exact h1 hand

end FatTree.Exits.K20.Trial
