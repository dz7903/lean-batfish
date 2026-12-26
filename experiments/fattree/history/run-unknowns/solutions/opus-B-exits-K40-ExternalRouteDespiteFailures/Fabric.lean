import experiments.fattree.spec.Spec

/-! # Prefix lists that only permit the fabric's own blocks -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish

theorem or_not_and (a b m : UInt32) (h : (a ||| ~~~m) = (b ||| ~~~m)) : (a &&& m) = (b &&& m) := by
  have h' := congrArg UInt32.toBitVec h
  apply UInt32.toBitVec_inj.mp
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at h' ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun x => BitVec.getLsbD x i) h'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_and] at this ⊢
  cases hm : m.toBitVec.getLsbD i <;> simp_all

/-- A line that only matches networks inside a block of the fabric. -/
def lineInFabric (line : RouteFilterLine) : Bool :=
  fabricBlocks.any fun q => decide (q.len.val ≤ line.lengthRange.lo) &&
    line.ipWildcard.wildcardMask == ~~~(netmask q.len) &&
    (line.ipWildcard.ip.bits &&& netmask q.len) == q.addr.bits

theorem permits_external {l : RouteFilterList} (hl : l.lines.all lineInFabric = true) {p : Prefix}
    (hp : External p) : l.permits p = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hline
    exfalso
    have hmem := Array.mem_of_find?_eq_some hline
    have hm := Array.find?_some hline
    simp only [Bool.and_eq_true, IpWildcard.containsIp, beq_iff_eq, SubRange.contains,
      decide_eq_true_eq] at hm
    have hok := Array.all_eq_true'.mp hl line hmem
    obtain ⟨q, hq, hqc⟩ := List.any_eq_true.mp hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqc
    obtain ⟨⟨hlen, hmask⟩, hip⟩ := hqc
    have := hp q hq
    simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at this
    rcases this with h | h
    · exact h (by have := hm.2.1; simp only [Fin.le_def]; omega)
    · apply h
      rw [hmask] at hm
      rw [← hip]
      exact or_not_and _ _ _ hm.1
  · rfl

end FatTree.Exits.K40.Trial
