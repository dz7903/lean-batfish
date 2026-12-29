import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Prefix lists that only match the fabric's own blocks
-/

namespace FT

open LeanBatfish FatTree

theorem or_not_and (x a m : UInt32) (h : (x ||| ~~~m) = (a ||| ~~~m)) : (x &&& m) = (a &&& m) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at *
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases ha : a.toBitVec.getLsbD i <;>
    cases hm : m.toBitVec.getLsbD i <;> simp_all

def rangeIn (r : NetRange) (q : Prefix) : Bool :=
  r.wild.wildcardMask == ~~~(netmask q.len) && r.wild.ip.bits == q.addr.bits &&
  (q.addr.bits &&& netmask q.len) == q.addr.bits && q.len.val ≤ r.lens.lo

theorem rangeIn_sound {r : NetRange} {q : Prefix} (h : rangeIn r q = true) {n : Prefix} (hn : r.mem n = true) :
    q.containsPrefix n = true := by
  simp only [rangeIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, hip⟩, hq⟩, hlo⟩ := h
  simp only [NetRange.mem, IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hn
  obtain ⟨hw, hl1, _⟩ := hn
  rw [hm, hip] at hw
  have := or_not_and _ _ _ hw
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨?_, by rw [this, hq]⟩
  show q.len.val ≤ n.len.val
  omega

/-- The list only permits prefixes inside the fabric's blocks. -/
def onlyFabric (l : RouteFilterList) : Bool :=
  l.permitRanges.all fun r => fabricBlocks.any (rangeIn r)

theorem onlyFabric_sound {l : RouteFilterList} (h : onlyFabric l = true) {p : Prefix} (hp : External p) :
    l.permits p = false := by
  cases hpe : l.permits p
  · rfl
  · obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound hpe
    simp only [onlyFabric, List.all_eq_true, List.any_eq_true] at h
    obtain ⟨q, hq, hin⟩ := h r hr
    have := rangeIn_sound hin hm
    rw [hp q hq] at this
    cases this

end FT
