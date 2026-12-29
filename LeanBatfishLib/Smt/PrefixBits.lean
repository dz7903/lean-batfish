import LeanBatfishLib.Smt.Eval

/-!
# Conditions on a prefix that is not known, in bits

A policy tests the prefix of a route by a prefix list (`RouteFilterList.permits`) or a prefix space
(`PrefixSpace.containsPrefix`), and a property or an interface by a block (`Prefix.containsPrefix`). When the lists are
closed terms and the prefix is a variable, `prefix_bits` writes each test out as comparisons on the 32 bits of the
address and on the length, which an SMT solver decides:

`if b &&& 0xFE000000#32 = 0x08000000#32 ∧ 16 ≤ n ∧ n ≤ 24 then true else false`

for `ip prefix-list L permit 8.0.0.0/7 ge 16 le 24`. Without it the solver knows nothing of a test but that the same list
gives the same answer on the same prefix.
-/

namespace LeanBatfish.Smt

open LeanBatfish

/-- One test: the answer when it matches, the mask, the bits under the mask, the least and the greatest length. -/
abbrev PrefixTest := Bool × BitVec 32 × BitVec 32 × Nat × Nat

/-- The answer of the first test that matches the prefix with address `b` and length `n`. -/
def prefixTests : List PrefixTest → BitVec 32 → Nat → Bool
  | [], _, _ => false
  | (a, m, v, lo, hi) :: ts, b, n => if b &&& m = v ∧ lo ≤ n ∧ n ≤ hi then a else prefixTests ts b n

def testOfLine (l : RouteFilterLine) : PrefixTest :=
  (l.action == .permit, ~~~l.ipWildcard.wildcardMask.toBitVec,
    l.ipWildcard.ip.bits.toBitVec &&& ~~~l.ipWildcard.wildcardMask.toBitVec, l.lengthRange.lo, l.lengthRange.hi)

/-- The tests of a prefix list. -/
def listTests (l : RouteFilterList) : List PrefixTest := l.lines.toList.map testOfLine

/-- The test of a block. -/
def blockTests (q : Prefix) : List PrefixTest :=
  [(true, (netmask q.len.val).toBitVec, q.addr.bits.toBitVec, q.len.val, 32)]

/-- The tests of a prefix space. -/
def spaceTests (s : PrefixSpace) : List PrefixTest :=
  s.toList.map fun r => (true, (netmask r.prefix.len.val).toBitVec, r.prefix.addr.bits.toBitVec,
    max r.prefix.len.val r.lengthRange.lo, r.lengthRange.hi)

theorem or_eq_iff (b i w : BitVec 32) : (b ||| w) = (i ||| w) ↔ b &&& ~~~w = i &&& ~~~w := by
  constructor <;> intro h <;> ext j hj <;> have := congrArg (·.getLsbD j) h <;>
    simp at this ⊢ <;> cases hb : b[j] <;> cases hi : i[j] <;> cases hw : w[j] <;> simp_all

theorem permits_eq_tests (l : RouteFilterList) (p : Prefix) :
    l.permits p = prefixTests (listTests l) p.addr.bits.toBitVec p.len.val := by
  unfold RouteFilterList.permits listTests
  rw [← Array.find?_toList]
  induction l.lines.toList with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, testOfLine, prefixTests, List.find?_cons]
    have hm : (x.ipWildcard.containsIp p.addr && x.lengthRange.contains p.len) =
        decide (p.addr.bits.toBitVec &&& ~~~x.ipWildcard.wildcardMask.toBitVec =
          x.ipWildcard.ip.bits.toBitVec &&& ~~~x.ipWildcard.wildcardMask.toBitVec ∧
          x.lengthRange.lo ≤ p.len.val ∧ p.len.val ≤ x.lengthRange.hi) := by
      rw [Bool.eq_iff_iff]
      simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [← or_eq_iff, ← UInt32.toBitVec_inj, UInt32.toBitVec_or, UInt32.toBitVec_or]
    rw [hm]
    by_cases h : (p.addr.bits.toBitVec &&& ~~~x.ipWildcard.wildcardMask.toBitVec =
          x.ipWildcard.ip.bits.toBitVec &&& ~~~x.ipWildcard.wildcardMask.toBitVec ∧
          x.lengthRange.lo ≤ p.len.val ∧ p.len.val ≤ x.lengthRange.hi)
    · rw [ite_eq_left h, decide_eq_true h]
    · rw [ite_eq_right h, decide_eq_false h]; exact ih

theorem containsPrefix_eq_tests (q p : Prefix) :
    q.containsPrefix p = prefixTests (blockTests q) p.addr.bits.toBitVec p.len.val := by
  have hn := p.len.isLt
  rw [Bool.eq_iff_iff]
  simp only [Prefix.containsPrefix, Prefix.containsIp, blockTests, prefixTests, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, Fin.le_def]
  rw [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
  split
  · next h => exact iff_of_true ⟨h.2.1, h.1⟩ rfl
  · next h => exact iff_of_false (fun h' => h ⟨h'.2, h'.1, by omega⟩) (by simp)

theorem spaceContains_eq_tests (s : PrefixSpace) (p : Prefix) :
    s.containsPrefix p = prefixTests (spaceTests s) p.addr.bits.toBitVec p.len.val := by
  unfold PrefixSpace.containsPrefix spaceTests
  rw [← Array.any_toList]
  induction s.toList with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, prefixTests, List.any_cons, ih]
    have hm : r.containsPrefix p = true ↔
        (p.addr.bits.toBitVec &&& (netmask r.prefix.len.val).toBitVec = r.prefix.addr.bits.toBitVec ∧
          max r.prefix.len.val r.lengthRange.lo ≤ p.len.val ∧ p.len.val ≤ r.lengthRange.hi) := by
      simp only [PrefixRange.containsPrefix, Prefix.containsPrefix, Prefix.containsIp, SubRange.contains,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Fin.le_def]
      rw [← UInt32.toBitVec_inj, UInt32.toBitVec_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h2, by omega, h4⟩
      · rintro ⟨h2, h3, h4⟩; exact ⟨⟨by omega, h2⟩, by omega, h4⟩
    split
    · next h => rw [hm.mpr h, Bool.true_or]
    · next h => rw [Bool.eq_false_iff.mpr fun h' => h (hm.mp h'), Bool.false_or]

open Lean Meta Simp Elab Tactic

/-- The tests of a closed list, block or space, computed. The kernel computes them again. -/
simproc_decl closedTests (prefixTests _ _ _) := fun e => do
  let ts := e.getArg! 0
  unless ts.isAppOf ``listTests || ts.isAppOf ``blockTests || ts.isAppOf ``spaceTests do return .continue
  if ts.hasFVar || ts.hasMVar || ts.hasLooseBVars then return .continue
  let some v ← evalToLiteral' ts | return .continue
  return .visit { expr := mkApp3 e.getAppFn v (e.getArg! 1) (e.getArg! 2) }

/-- The tests of prefixes against closed lists, blocks and spaces in a term. -/
def prefixTestsIn (e : Expr) : Array Expr :=
  let isTest (t : Expr) : Bool :=
    (t.isAppOfArity ``RouteFilterList.permits 2 || t.isAppOfArity ``Prefix.containsPrefix 2 ||
      t.isAppOfArity ``PrefixSpace.containsPrefix 2) && !t.appFn!.appArg!.hasFVar && !t.hasLooseBVars
  let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
    if isTest e then (if acc.contains e then acc else acc.push e)
    else match e with
      | .app f a => go a (go f acc)
      | .lam _ d b _ | .forallE _ d b _ => go b (go d acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ e | .proj _ _ e => go e acc
      | _ => acc
  go e #[]

/-- Write out the tests of prefixes against closed lists, everywhere in the goal, and the prefixes in bits. -/
elab "prefix_bits" : tactic => do
  evalTactic (← `(tactic| try simp only [permits_eq_tests, containsPrefix_eq_tests, spaceContains_eq_tests, closedTests,
    prefixTests] at *))
  if (← getUnsolvedGoals).isEmpty then return
  let mut g ← getMainGoal
  -- A prefix: its address, its bits, its length.
  let isOne (n : Name) (d : LocalDecl) : MetaM Bool := do return (← whnfR (← instantiateMVars d.type)).isAppOf n
  for n in [``Prefix, ``Ip, ``UInt32, ``Fin] do
    let vars ← g.withContext do (← getLCtx).foldlM (init := #[]) fun acc d => do
      if !d.isImplementationDetail && (← isOne n d) then return acc.push d.userName else return acc
    for _ in vars do
      let some d ← g.withContext do (← getLCtx).findDeclRevM? fun d => do
          if !d.isImplementationDetail && (← isOne n d) then return some d else return none
        | break
      let gs ← try g.cases d.fvarId catch _ => break
      let some s := gs[0]? | break
      g := s.mvarId
  replaceMainGoal [g]
  evalTactic (← `(tactic| try dsimp only at *))

end LeanBatfish.Smt
