import experiments.fattree.runs.trial.Transfer

/-!
# Prefix lists of the fabric do not permit external prefixes
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

theorem UInt32.and_of_or_not (x a m : UInt32) (h : (x ||| ~~~m) = (a ||| ~~~m)) :
    (x &&& m) = (a &&& m) := by
  apply UInt32.toBitVec_inj.mp
  have h' := congrArg UInt32.toBitVec h
  ext i hi
  have := congrArg (fun v => v[i]) h'
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getElem_or,
    BitVec.getElem_and, BitVec.getElem_not] at this ⊢
  cases hm : m.toBitVec[i] <;> simp_all

/-- The prefixes under fabric block `q`. -/
def blockRange (q : Prefix) : NetRange := ⟨IpWildcard.ofPrefix q, ⟨q.len, 32⟩⟩

theorem containsPrefix_of_blockRange {q n : Prefix} (hq : (q.addr.bits &&& netmask q.len) = q.addr.bits)
    (h : (blockRange q).mem n = true) : q.containsPrefix n = true := by
  simp only [blockRange, NetRange.mem, IpWildcard.ofPrefix, IpWildcard.make, IpWildcard.containsIp,
    SubRange.contains, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hip, hlo, _⟩ := h
  have := UInt32.and_of_or_not _ _ _ (by simpa using hip)
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨by have := of_decide_eq_true hlo; exact this, ?_⟩
  rw [this, hq, hq]

/-- Every permit line of `l` is under a fabric block. -/
def fabricList (l : RouteFilterList) : Bool :=
  l.permitRanges.all fun r => fabricBlocks.any fun q =>
    r.subset (blockRange q) && ((q.addr.bits &&& netmask q.len) == q.addr.bits)

theorem permits_external {l : RouteFilterList} (hl : fabricList l = true) {p : Prefix}
    (hp : External p) : l.permits p = false := by
  cases h : l.permits p with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound h
    simp only [fabricList, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨q, hq, hs, hqq⟩ := hl r hr
    have := containsPrefix_of_blockRange hqq (NetRange.mem_of_subset hm hs)
    rw [hp q hq] at this
    cases this

end FatTreeProof
