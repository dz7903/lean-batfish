import experiments.fattree.spec.Spec

/-!
# Prefix lists never match an external prefix

A permit line whose wildcard is that of a fabric block `q`, for lengths at least `q`'s, matches
only prefixes inside `q` (`line_matches`). So a route-filter list made of such lines (and of
deny lines) permits no `External` prefix (`permits_external`).
-/

namespace FatTreeProof

open LeanBatfish FatTree

theorem or_not_mask {x a m : UInt32} (h : (x ||| ~~~m) = ((a &&& ~~~(~~~m)) ||| ~~~m)) :
    (x &&& m) = (a &&& m) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at h ⊢
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and] at e
  simp only [BitVec.getElem_and]
  have hx := (BitVec.getLsbD_eq_getElem (x := x.toBitVec) hi)
  have ha := (BitVec.getLsbD_eq_getElem (x := a.toBitVec) hi)
  have hm := (BitVec.getLsbD_eq_getElem (x := m.toBitVec) hi)
  rw [← hx, ← ha, ← hm]
  cases hxi : x.toBitVec.getLsbD i <;> cases hai : a.toBitVec.getLsbD i <;>
    cases hmi : m.toBitVec.getLsbD i <;> simp_all

theorem line_matches {q p : Prefix} (hq : (q.addr.bits &&& netmask q.len) = q.addr.bits)
    {line : RouteFilterLine} (hw : line.ipWildcard = IpWildcard.ofPrefix q)
    (hlo : q.len.val ≤ line.lengthRange.lo)
    (hm : (line.ipWildcard.containsIp p.addr && line.lengthRange.contains p.len) = true) :
    q.containsPrefix p = true := by
  simp only [Bool.and_eq_true, SubRange.contains, decide_eq_true_eq] at hm
  obtain ⟨hip, hl, _⟩ := hm
  rw [hw] at hip
  simp only [IpWildcard.containsIp, IpWildcard.ofPrefix, IpWildcard.make, beq_iff_eq] at hip
  have := or_not_mask hip
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨by show q.len.val ≤ p.len.val; omega, ?_⟩
  rw [this, hq]

theorem fabric_normal : ∀ q ∈ fabricBlocks, (q.addr.bits &&& netmask q.len) = q.addr.bits := by
  decide

theorem permits_external {l : RouteFilterList} {p : Prefix} (hp : External p)
    (hl : l.lines.all (fun line => line.action != .permit || fabricBlocks.any fun q =>
      line.ipWildcard == IpWildcard.ofPrefix q && q.len.val ≤ line.lengthRange.lo) = true) :
    l.permits p = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hfind
    have hmem := Array.mem_of_find?_eq_some hfind
    have hmatch := Array.find?_some hfind
    simp only [Array.all_eq_true'] at hl
    have := hl line hmem
    cases ha : line.action with
    | deny => rfl
    | permit =>
      rw [ha] at this
      simp only [bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨q, hq, hw, hlo⟩ := this
      have := line_matches (fabric_normal q hq) hw hlo hmatch
      rw [hp q hq] at this
      cases this
  · rfl

end FatTreeProof
