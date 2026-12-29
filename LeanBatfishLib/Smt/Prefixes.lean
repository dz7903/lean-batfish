import LeanBatfish

/-!
# Prefix lists and a prefix that is not known

A property says that a prefix lies outside some address blocks (`∀ q ∈ blocks, q.containsPrefix p =
false`); a policy refuses it, or not, by a prefix list. `permits_eq_false` goes from one to the
other: a list whose lines each lie within one of the blocks (`linesIn`, checked by evaluation) does not
permit a prefix outside them.
-/

namespace LeanBatfish

/-- What the line matches lies within the block `q`. -/
def RouteFilterLine.within (l : RouteFilterLine) (q : Prefix) : Bool :=
  (l.ipWildcard.wildcardMask &&& netmask q.len.val == 0) &&
    (l.ipWildcard.ip.bits &&& netmask q.len.val == q.addr.bits) && decide (q.len.val ≤ l.lengthRange.lo)

/-- Every line that permits lies within one of the blocks. A closed check. -/
def RouteFilterList.linesIn (l : RouteFilterList) (blocks : List Prefix) : Bool :=
  l.lines.all fun line => line.action != .permit || blocks.any line.within

theorem within_bits {ip a w m : UInt32} (hw : (w &&& m == 0) = true) (h : (ip ||| w) = (a ||| w)) :
    a &&& m = ip &&& m := by
  simp only [beq_iff_eq] at hw
  rw [← UInt32.toBitVec_inj] at *
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at *
  generalize ip.toBitVec = x at *
  generalize a.toBitVec = y at *
  generalize w.toBitVec = z at *
  generalize m.toBitVec = u at *
  ext i hi
  have h1 := congrArg (fun b : BitVec 32 => b.getLsbD i) h
  have h2 := congrArg (fun b : BitVec 32 => b.getLsbD i) hw
  simp at h1 h2 ⊢
  cases hx : x[i] <;> cases hy : y[i] <;> cases hz : z[i] <;> cases hu : u[i] <;> simp_all

/-- **A prefix outside the blocks is not permitted** by a list whose lines lie within them. -/
theorem RouteFilterList.permits_eq_false {l : RouteFilterList} {blocks : List Prefix}
    (hl : l.linesIn blocks = true) {p : Prefix} (hp : ∀ q ∈ blocks, q.containsPrefix p = false) :
    l.permits p = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hline
    have hmem := Array.mem_of_find?_eq_some hline
    have hmatch := Array.find?_some hline
    simp only [linesIn, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at hl
    rcases hl line hmem with h | ⟨q, hq, hw⟩
    · simpa using h
    · exfalso
      have hno := hp q hq
      simp only [RouteFilterLine.within, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [Bool.and_eq_true] at hmatch
      obtain ⟨hip, hlen⟩ := hmatch
      simp only [IpWildcard.containsIp, beq_iff_eq] at hip
      simp only [SubRange.contains, Bool.and_eq_true, decide_eq_true_eq] at hlen
      have hb := within_bits hw.1.1 hip.symm
      simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        beq_eq_false_iff_ne, ne_eq, Fin.le_def] at hno
      have h1 := hw.2
      have h2 := hw.1.2
      simp only [beq_iff_eq] at h2
      rcases hno with h | h
      · omega
      · exact h (hb.trans h2)
  · rfl

end LeanBatfish
