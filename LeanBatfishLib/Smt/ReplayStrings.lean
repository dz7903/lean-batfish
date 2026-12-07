import LeanBatfishLib.Smt.ReDecide

/-!
# Replaying cvc5's reasoning about strings and regular membership

Lean proofs of the CPC rules cvc5 uses on strings beyond those of `Replay`: evaluation of
membership of constant strings and inclusion of concrete regexes (decided on syntax, by
`ReDecide`), and the rules of the string solver about concatenations, lengths and substrings.
-/

namespace LeanBatfish.Smt

/-! ## Membership in constant regexes -/

theorem inRe_range_iff (x lo hi : String) (hlo : lo.length = 1) (hhi : hi.length = 1)
    (hmax : smtToCode hi < 196607) :
    InRe x (reRange lo hi) ↔ smtToCode lo ≤ smtToCode x ∧ smtToCode x ≤ smtToCode hi := by
  obtain ⟨a, ha⟩ : ∃ a, lo.toList = [a] :=
    List.length_eq_one_iff.mp (by rw [String.length_toList]; exact hlo)
  obtain ⟨b, hb⟩ : ∃ b, hi.toList = [b] :=
    List.length_eq_one_iff.mp (by rw [String.length_toList]; exact hhi)
  simp only [InRe, reRange, smtToCode, ha, hb, List.cons.injEq, and_true, exists_and_left,
    exists_eq_left'] at hmax ⊢
  rcases hx : x.toList with _ | ⟨c, _ | ⟨d, l⟩⟩
  · simp; omega
  · simp only [List.cons.injEq, and_true, exists_eq_left']
    show (a.toNat ≤ c.toNat ∧ c.toNat ≤ b.toNat) ↔ _
    omega
  · simp; omega

register_replay_rule CPC high << ("str-in-re-range-elim" ..) => by
  exact inRe_range_iff _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) >>

theorem smtToCode_bounds (x : String) (h : Int.ofNat x.length = 1) :
    smtToCode x ≥ 0 ∧ smtToCode x < 196608 := by
  obtain ⟨c, hc⟩ : ∃ c, x.toList = [c] :=
    List.length_eq_one_iff.mp (by rw [String.length_toList]; exact Int.ofNat.inj h)
  simp only [smtToCode, hc]
  omega

theorem smtToCode_neg (x : String) (h : ¬ Int.ofNat x.length = 1) : smtToCode x = -1 := by
  unfold smtToCode
  split
  · rename_i c hc
    exact absurd (by rw [← String.length_toList, hc]; rfl) h
  · rfl

-- cvc5's reduction of `str.to_code`: a code of its alphabet, or -1.
register_replay_rule CPC high << ("string_eager_reduction" ..) => by
  zeta_lets
  split <;> first | exact smtToCode_bounds _ ‹_› | exact smtToCode_neg _ ‹_› >>

theorem reConcat_app {A B : RegLan} {u v : List Char} (hu : A u) (hv : B v) :
    reConcat A B (u ++ v) := ⟨u, v, rfl, hu, hv⟩

-- `re_concat`: the concatenation of words of each language is a word of their concatenation.
register_replay_rule CPC high << ("re_concat" ..) => by
  zeta_lets
  simp only [InRe, String.toList_append, List.append_assoc] at *
  repeat (first | assumption | apply reConcat_app) >>

-- `re_inter`: a word of both languages is a word of their intersection.
register_replay_rule CPC high << ("re_inter" ..) => by
  zeta_lets
  simp only [InRe, reInter] at *
  exact ⟨by assumption, by assumption⟩ >>

register_replay_rule CPC high << ("str-in-re-eval" ..) => by re_eval >>
register_replay_rule CPC high << ("re-inter-inclusion" ..) => by re_inclusion >>

/-! ## Unfolding membership in a concatenation

cvc5's `re_unfold_pos` splits a word of `re.++ r₀ … rₙ` into words of each `rᵢ`: the skolem
`@re_unfold_pos_component s (re.++ r₀ … rₙ) i`, decoded as `reUnfoldComp`, or the constant `t`
itself when `rᵢ` is `str.to_re t`. -/

/-- The concatenation of a list of strings, nested to the left as cvc5's `str.++` decodes. -/
def appendAll : List String → String
  | [] => ""
  | a :: l => l.foldl (· ++ ·) a

theorem join_eq_appendAll (l : List String) : String.join l = appendAll l := by
  cases l with
  | nil => rfl
  | cons a l => simp only [String.join, List.foldl_cons, String.empty_append, appendAll]

theorem inRe_concatOf_decomposes :
    ∀ (rs : List RegLan) (s : String), InRe s (concatOf rs) → ∃ ks, Decomposes s rs ks
  | [], s, h => by
    have : s = "" := String.toList_inj.mp h
    subst this
    exact ⟨[], rfl, rfl, by simp⟩
  | [r], s, h => ⟨[s], rfl, by simp [String.join], by
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact h⟩
  | r :: r' :: rs, s, h => by
    obtain ⟨u, v, hs, hu, hv⟩ := h
    obtain ⟨ks, hlen, hjoin, hmem⟩ :=
      inRe_concatOf_decomposes (r' :: rs) (String.ofList v) (by simpa [InRe] using hv)
    refine ⟨String.ofList u :: ks, by simp [hlen], ?_, ?_⟩
    · rw [String.join_cons, hjoin]
      apply String.toList_inj.mp
      simp [hs]
    · intro j hj
      cases j with
      | zero => simpa using hu
      | succ j =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
        simpa using hmem j hj

theorem map_range_getElem! (ks : List String) :
    (List.range ks.length).map (fun i => ks[i]!) = ks := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem reUnfoldComp_spec {s : String} {rs : List RegLan} (h : InRe s (concatOf rs)) :
    String.join ((List.range rs.length).map fun (i : Nat) => reUnfoldComp s rs (i : Int)) = s ∧
    ∀ i < rs.length, rs[i]! (reUnfoldComp s rs (i : Int)).toList := by
  have hd := inRe_concatOf_decomposes rs s h
  have hk : ∀ i : Nat, reUnfoldComp s rs (i : Int) = (Classical.choose hd)[i]! := by
    intro i; simp [reUnfoldComp, hd]
  obtain ⟨hlen, hjoin, hmem⟩ := Classical.choose_spec hd
  simp only [hk]
  refine ⟨?_, fun i hi => hmem i (hlen ▸ hi)⟩
  rw [← hlen, map_range_getElem!, hjoin]

open Lean Meta Elab Tactic in
/-- Proves cvc5's `re_unfold_pos` from the membership in a concatenation among the
hypotheses. -/
elab "unfold_pos" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← zetaReduce (← instantiateMVars decl.type)
    let (``InRe, #[s, r]) := ty.getAppFnArgs | continue
    unless r.isAppOfArity ``reConcat 2 do continue
    let comps := concatComponents r
    let rs ← mkListLit (mkConst ``RegLan) comps
    let sS ← Term.exprToSyntax s
    let rsS ← Term.exprToSyntax rs
    let hS ← Term.exprToSyntax decl.toExpr
    let hj := mkIdent `unfold_hj
    let hm := mkIdent `unfold_hm
    evalTactic (← `(tactic| obtain ⟨$hj, $hm⟩ := reUnfoldComp_spec (s := $sS) (rs := $rsS) $hS))
    let mut parts : Array Term := #[]
    let mut rewrites : Array Ident := #[]
    for i in [:comps.length] do
      let iS := Syntax.mkNumLit (toString i)
      let ri ← Term.exprToSyntax comps[i]!
      let comp ← `(reUnfoldComp $sS $rsS (($iS : Nat) : Int))
      parts := parts.push comp
      let hmi := mkIdent (Name.mkSimple s!"unfold_hm{i}")
      evalTactic (← `(tactic| have $hmi : $ri ($comp).toList := $hm $iS (by decide)))
      if comps[i]!.isAppOfArity ``reStr 1 then
        let t ← Term.exprToSyntax comps[i]!.appArg!
        let hki := mkIdent (Name.mkSimple s!"unfold_hk{i}")
        evalTactic (← `(tactic| have $hki : $comp = $t := String.toList_inj.mp $hmi))
        rewrites := rewrites.push hki
    let hj' := mkIdent `unfold_hj'
    evalTactic (← `(tactic|
      have $hj' : appendAll [$parts,*] = $sS := (join_eq_appendAll _).symm.trans $hj))
    for hk in rewrites do
      evalTactic (← `(tactic| rw [$hk:ident] at $hj':ident))
    evalTactic (← `(tactic| first
      | exact ($hj').symm
      | (and_intros <;> first
          | exact ($hj').symm
          | assumption
          | trivial
          | exact (inRe_str _ _).mpr rfl)))
    return
  throwError "unfold_pos: no membership in a concatenation"

register_replay_rule CPC high << ("re_unfold_pos" ..) => by unfold_pos >>

/-! ## Equations between concatenations

Equations of strings are read as equations of their lists of characters, where constants are
lists of character literals, concatenations are nested to the right and common prefixes and
suffixes cancel. -/

/-- Rewrites equations of strings into equations of lists of characters, in a normal form. -/
macro "str_lists" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [← String.toList_inj, String.toList_append, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil, List.append_cancel_left_eq, List.append_cancel_right_eq,
    List.cons.injEq, true_and, and_true, String.reduceToList, Char.reduceEq] $[$loc]?)

theorem string_eq_iff_reverse (s t : String) : s = t ↔ s.toList.reverse = t.toList.reverse := by
  rw [List.reverse_inj, String.toList_inj]

/-- Rewrites equations of strings into equations of their reversed lists of characters, where
common suffixes cancel. -/
macro "str_lists_rev" loc:(ppSpace Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [string_eq_iff_reverse, String.toList_append, List.reverse_append, List.append_assoc,
    String.reduceToList, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil, List.append_cancel_left_eq, List.append_cancel_right_eq, List.cons.injEq,
    true_and, and_true, Char.reduceEq] $[$loc]?)

open Lean Elab Tactic Meta in
/-- Fails unless the goal mentions no local variable. -/
elab "guard_closed" : tactic => withMainContext do
  let t ← zetaReduce (← instantiateMVars (← getMainTarget))
  if t.hasFVar || t.hasMVar then throwError "the goal is not closed"

-- `evaluate` on closed string terms, which replay's own evaluation does not unfold (see the end
-- of this file): by the kernel's evaluation.
register_replay_rule CPC high << ("evaluate" ..) => by
  guard_closed
  decide +kernel >>

-- `aci_norm` on strings: both sides have the same list of characters.
register_replay_rule CPC high << ("aci_norm" ..) => by
  zeta_lets
  str_lists >>

-- `str-concat-unify` (and `-rev`): an equation of concatenations with a common prefix (suffix)
-- is the equation of the rests.
register_replay_rule CPC high << ("str-concat-unify" ..) | ("str-concat-unify-rev" ..) => by
  zeta_lets
  first
  | (str_lists; done)
  | (str_lists_rev; done) >>

register_replay_rule CPC high << ("concat_eq" ..) => by
  zeta_lets
  first
  | (str_lists at *; assumption)
  | (str_lists_rev at *; assumption) >>

/-! ## Substrings -/

open Crush.Replay

theorem toList_stringSubstr (s : String) (i n : Int) :
    (stringSubstr s i n).toList = if i < 0 then [] else (s.toList.drop i.toNat).take n.toNat := by
  unfold stringSubstr
  split
  · rfl
  · rw [String.Slice.toList_copy_take]; simp [String.toList_copy_drop]

theorem length_stringSubstr (s : String) (i n : Int) :
    (stringSubstr s i n).length = if i < 0 then 0 else min n.toNat (s.length - i.toNat) := by
  rw [← String.length_toList, toList_stringSubstr]
  split <;> simp [String.length_toList]

/-- A string with prefix `p` is `p` followed by the rest of it. -/
theorem eq_of_prefix {t p : String} (h : p.toList <+: t.toList) :
    t = p ++ stringSubstr t (Int.ofNat p.length) (Int.ofNat t.length - Int.ofNat p.length) := by
  apply String.toList_inj.mp
  have hl := h.length_le
  simp only [String.length_toList] at hl
  rw [String.toList_append, toList_stringSubstr]
  simp only [Int.ofNat_eq_natCast, show ¬ ((p.length : Int) < 0) by omega, ite_false,
    Int.toNat_natCast]
  have : ((t.length : Int) - (p.length : Int)).toNat = t.length - p.length := by omega
  rw [this, List.take_of_length_le (by simp [String.length_toList])]
  exact (List.prefix_iff_eq_append.mp (by simpa [String.length_toList] using h)).symm

/-- A string with suffix `p` is the rest of it followed by `p`. -/
theorem eq_of_suffix {t p : String} (h : p.toList <:+ t.toList) :
    t = stringSubstr t 0 (Int.ofNat t.length - Int.ofNat p.length) ++ p := by
  apply String.toList_inj.mp
  have hl := h.length_le
  simp only [String.length_toList] at hl
  rw [String.toList_append, toList_stringSubstr]
  simp only [Int.ofNat_eq_natCast, Int.lt_irrefl, ite_false, Int.toNat_zero, List.drop_zero]
  have : ((t.length : Int) - (p.length : Int)).toNat = t.length - p.length := by omega
  rw [this]
  obtain ⟨u, hu⟩ := h
  have hlen : t.length = u.length + p.length := by
    rw [← String.length_toList, ← hu]; simp [String.length_toList]
  rw [← hu, hlen, Nat.add_sub_cancel, List.take_left' rfl]

/-! ## Lengths -/

/-- The length of a substring, as linear arithmetic. -/
theorem substr_len_cases (s : String) (i n : Int) :
    (i < 0 ∧ Int.ofNat (stringSubstr s i n).length = 0) ∨
    (0 ≤ i ∧ Int.ofNat (stringSubstr s i n).length = max 0 (min n (Int.ofNat s.length - i))) := by
  rw [length_stringSubstr]
  split <;> simp only [Int.ofNat_eq_natCast] <;> omega

/-- The length of a conditional string, as linear arithmetic. -/
theorem ite_len_cases {c : Prop} [Decidable c] (a b : String) :
    (c ∧ Int.ofNat (if c then a else b).length = Int.ofNat a.length) ∨
    (¬ c ∧ Int.ofNat (if c then a else b).length = Int.ofNat b.length) := by
  by_cases h : c <;> simp [h]

open Lean in
/-- The applications of `stringSubstr`, and the conditional strings, in `e`. -/
partial def collectSubstrs (e : Expr) : Array Expr :=
  let rec go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if e.isAppOfArity ``stringSubstr 3 ||
        (e.isAppOfArity ``ite 5 && e.appFn!.appFn!.appFn!.appFn!.appArg!.isConstOf ``String)
      then acc.push e else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ b => go b acc
    | _ => acc
  go e #[]

open Lean Meta Elab Tactic in
/-- Linear arithmetic over lengths of strings: states the length of each substring in the goal
and the hypotheses (`substr_len_cases`), then `omega`. -/
elab "str_omega" : tactic => withMainContext do
  let mut terms : Std.HashSet Expr := {}
  let mut exprs := #[← instantiateMVars (← getMainTarget)]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do exprs := exprs.push (← instantiateMVars decl.type)
  for e in exprs do
    let e ← zetaReduce e
    for x in collectSubstrs e do
      terms := terms.insert x
  for x in terms do
    let args := x.getAppArgs
    let fact := if x.isAppOfArity ``ite 5 then
        mkAppN (mkConst ``ite_len_cases) #[args[1]!, args[2]!, args[3]!, args[4]!]
      else mkAppN (mkConst ``substr_len_cases) #[args[0]!, args[1]!, args[2]!]
    let goal ← getMainGoal
    let (_, goal) ← (← goal.assert `substr_len (← inferType fact) fact).intro1P
    replaceMainGoal [goal]
  evalTactic (← `(tactic| (
    simp only [String.length_append, Int.ofNat_eq_natCast, Int.natCast_add, eq_iff_iff, iff_true,
      iff_false, ge_iff_le, gt_iff_lt] at *
    first
    | omega
    | (constructor <;> intro <;> omega))))

theorem substr_combine1 (s : String) (n1 m1 n2 m2 : Int) (h1 : n1 ≥ 0) (h2 : n2 ≥ 0)
    (h3 : m2 - (m1 - n2) ≥ 0) :
    stringSubstr (stringSubstr s n1 m1) n2 m2 = stringSubstr s (n1 + n2) (m1 - n2) := by
  apply String.toList_inj.mp
  simp only [toList_stringSubstr, show ¬ n1 < 0 by omega, show ¬ n2 < 0 by omega,
    show ¬ n1 + n2 < 0 by omega, ite_false, List.drop_take, List.take_take, List.drop_drop]
  have e1 : (n1 + n2).toNat = n1.toNat + n2.toNat := by omega
  have e2 : min m2.toNat (m1.toNat - n2.toNat) = (m1 - n2).toNat := by omega
  rw [e1, e2, Nat.add_comm]

register_replay_rule CPC high << ("str-substr-combine1" ..) => by
  zeta_lets
  apply substr_combine1 <;> str_omega >>

/-- Closes linear facts about lengths of concatenations and substrings. -/
macro "str_arith" : tactic => `(tactic| (
  zeta_lets
  simp only [String.length_append, Int.ofNat_eq_natCast, Int.natCast_add, length_stringSubstr,
    eq_iff_iff, iff_true, iff_false] at *
  first
  | omega
  | (constructor <;> intro <;> omega)
  | (split at * <;> omega)))

register_replay_rule CPC high <<
  ("str-len-concat-rec" ..) | ("arith-string-pred-entail" ..) |
  ("arith-string-pred-safe-approx" ..) => by first | str_arith | (zeta_lets; str_omega) >>

/-! ## Constant propagation

From `t₁ ++ d ++ … = c ++ …` with `t₁` nonempty and `c`, `d` constants, cvc5's `concat_cprop`
concludes that a prefix `p` of `c` is a prefix of `t₁`: when `t₁` is shorter than `p`, the
rest of `c` after `t₁` would have to agree with `d`, which `cpropOk` rules out by computation. -/

/-- No split of `c` before `n` leaves a rest compatible with `d` (one a prefix of the other). -/
def cpropOk (c d : List Char) (n : Nat) : Bool :=
  (List.range n).all fun k => k == 0 || !((c.drop k).isPrefixOf d || d.isPrefixOf (c.drop k))

theorem cprop_list {t d R c S : List Char} (h : t ++ (d ++ R) = c ++ S) (hne : t ≠ []) (n : Nat)
    (hchk : cpropOk c d n = true) : c.take n <+: t := by
  rcases List.append_eq_append_iff.mp h with ⟨a, hc, hd⟩ | ⟨b, ht, _⟩
  · by_cases hk : t.length < n
    · exfalso
      have hpos : 0 < t.length := List.length_pos_iff.mpr hne
      have := List.all_eq_true.mp hchk t.length (List.mem_range.mpr hk)
      have hdrop : c.drop t.length = a := by simp [hc]
      simp only [hdrop, Bool.or_eq_true, beq_iff_eq, Nat.pos_iff_ne_zero.mp hpos, false_or,
        Bool.not_eq_true', Bool.or_eq_false_iff] at this
      rcases List.append_eq_append_iff.mp hd with ⟨x, ha, _⟩ | ⟨y, hd', _⟩
      · have : d.isPrefixOf a = true := List.isPrefixOf_iff_prefix.mpr ⟨x, ha.symm⟩
        simp_all
      · have : a.isPrefixOf d = true := List.isPrefixOf_iff_prefix.mpr ⟨y, hd'.symm⟩
        simp_all
    · rw [hc, List.take_append_of_le_length (by omega)]
      exact List.take_prefix _ _
  · rw [ht]
    exact (List.take_prefix n c).trans (List.prefix_append c b)

theorem cprop_prefix (t d R c S p : String) (h : t ++ (d ++ R) = c ++ S)
    (hne : ¬ Int.ofNat t.length = 0)
    (hp : (p.toList.isPrefixOf c.toList && cpropOk c.toList d.toList p.length) = true) :
    p.toList <+: t.toList := by
  simp only [Bool.and_eq_true] at hp
  have h' : t.toList ++ (d.toList ++ R.toList) = c.toList ++ S.toList := by
    simpa only [String.toList_append] using congrArg String.toList h
  have hne' : t.toList ≠ [] := by
    intro h0; apply hne; simp [← String.length_toList, h0]
  have hpre := cprop_list h' hne' p.length hp.2
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hp.1
  have : c.toList.take p.length = p.toList := by
    rw [← hu, List.take_append_of_le_length (by simp [String.length_toList])]
    simp [← String.length_toList]
  rwa [this] at hpre

theorem cprop_suffix (t d R c S p : String) (h : R ++ d ++ t = S ++ c)
    (hne : ¬ Int.ofNat t.length = 0)
    (hp : (p.toList.reverse.isPrefixOf c.toList.reverse &&
      cpropOk c.toList.reverse d.toList.reverse p.length) = true) :
    p.toList <:+ t.toList := by
  simp only [Bool.and_eq_true] at hp
  have h' : t.toList.reverse ++ (d.toList.reverse ++ R.toList.reverse) =
      c.toList.reverse ++ S.toList.reverse := by
    have := congrArg (fun s : String => s.toList.reverse) h
    simpa only [String.toList_append, List.reverse_append, List.append_assoc] using this
  have hne' : t.toList.reverse ≠ [] := by
    intro h0; apply hne; simp [← String.length_toList, List.reverse_eq_nil_iff.mp h0]
  have hpre := cprop_list h' hne' p.length hp.2
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.mp hp.1
  have : c.toList.reverse.take p.length = p.toList.reverse := by
    rw [← hu, List.take_append_of_le_length (by simp [String.length_toList])]
    rw [List.take_of_length_le (by simp [String.length_toList])]
  rw [this] at hpre
  exact List.reverse_prefix.mp hpre

open Lean Meta Elab Tactic in
/-- The components of a concatenation of strings, as `str.++` decodes (nested to the left). -/
partial def strComps (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => strComps a ++ strComps b
  | _ => [e]

open Lean Meta in
/-- The concatenation of `es`, nested to the left; `""` when there are none. -/
def strConcat (es : List Expr) : MetaM Expr := do
  match es with
  | [] => return mkStrLit ""
  | e :: es => es.foldlM (fun acc x => mkAppM ``HAppend.hAppend #[acc, x]) e

/-- A string starting with the one-character string `p` is `p` followed by the rest of it. -/
theorem eq_of_prefix_one {t p : String} (hp : p.length = 1) (h : p.toList <+: t.toList) :
    t = p ++ stringSubstr t 1 (Int.ofNat t.length - 1) := by
  have := eq_of_prefix h
  simp only [hp] at this
  exact this

/-- A string ending with the one-character string `p` is the rest of it followed by `p`. -/
theorem eq_of_suffix_one {t p : String} (hp : p.length = 1) (h : p.toList <:+ t.toList) :
    t = stringSubstr t 0 (Int.ofNat t.length - 1) ++ p := by
  have := eq_of_suffix h
  simp only [hp] at this
  exact this

open Lean Meta Elab Tactic in
/-- Proves cvc5's `concat_cprop` (and `rev` form), or with `single` its `concat_csplit`, from the
equation among the hypotheses. -/
def cpropCore (single : Bool) : TacticM Unit := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← zetaReduce (← instantiateMVars decl.type)
    let some (tyS, lhs, rhs) := ty.eq? | continue
    unless tyS.isConstOf ``String do continue
    let ls := strComps lhs
    let rs := strComps rhs
    let isLit (e : Expr) := e.isStringLit
    let hS ← Term.exprToSyntax decl.toExpr
    -- forward: `t ++ d ++ R = c ++ S`
    if ls.length ≥ 1 && rs.length ≥ 1 && isLit rs[0]! then
      let t := ls[0]!
      let (d, rest) := if ls.length ≥ 2 && isLit ls[1]! then (ls[1]!, ls.drop 2)
        else (mkStrLit "", ls.drop 1)
      let tS ← Term.exprToSyntax t
      let dS ← Term.exprToSyntax d
      let RS ← Term.exprToSyntax (← strConcat rest)
      let cS ← Term.exprToSyntax rs[0]!
      let SS ← Term.exprToSyntax (← strConcat (rs.drop 1))
      let saved ← saveState
      try
        if single then evalTactic (← `(tactic| apply eq_of_prefix_one (by decide +kernel)))
        else evalTactic (← `(tactic| apply eq_of_prefix))
        evalTactic (← `(tactic| (
          exact cprop_prefix $tS $dS $RS $cS $SS _
            (by have h := $hS; str_lists at h ⊢; exact h) (by assumption) (by decide +kernel))))
        return
      catch _ => saved.restore
    -- reverse: `R ++ d ++ t = S ++ c`
    if ls.length ≥ 1 && rs.length ≥ 1 && isLit rs.getLast! then
      let t := ls.getLast!
      let n := ls.length
      let (d, rest) := if n ≥ 2 && isLit ls[n - 2]! then (ls[n - 2]!, ls.take (n - 2))
        else (mkStrLit "", ls.take (n - 1))
      let tS ← Term.exprToSyntax t
      let dS ← Term.exprToSyntax d
      let RS ← Term.exprToSyntax (← strConcat rest)
      let cS ← Term.exprToSyntax rs.getLast!
      let SS ← Term.exprToSyntax (← strConcat (rs.take (rs.length - 1)))
      let saved ← saveState
      try
        if single then evalTactic (← `(tactic| apply eq_of_suffix_one (by decide +kernel)))
        else evalTactic (← `(tactic| apply eq_of_suffix))
        evalTactic (← `(tactic| (
          exact cprop_suffix $tS $dS $RS $cS $SS _
            (by have h := $hS; str_lists at h ⊢; exact h) (by assumption) (by decide +kernel))))
        return
      catch _ => saved.restore
  throwError "cprop: no equation to propagate constants from"

elab "cprop" : tactic => cpropCore false
elab "csplit" : tactic => cpropCore true

register_replay_rule CPC high << ("concat_cprop" ..) => by cprop >>

-- `concat_csplit`: the first (or last) character of a nonempty component facing a constant is
-- the constant's.
register_replay_rule CPC high << ("concat_csplit" ..) => by
  zeta_lets
  csplit >>

/-! ## Length propagation

cvc5's `concat_lprop`: from `t₁ ++ t₂ = s₁ ++ s₂` and `|t₁| > |s₁|`, `s₁` is a proper prefix
of `t₁` (and with `rev`, a proper suffix). -/

theorem lprop_prefix {t1 t2 s1 s2 : String} (h : t1 ++ t2 = s1 ++ s2)
    (hl : Int.ofNat t1.length > Int.ofNat s1.length) : s1.toList <+: t1.toList := by
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  rcases List.append_eq_append_iff.mp h' with ⟨a, hs, _⟩ | ⟨b, ht, _⟩
  · have := congrArg List.length hs
    simp only [List.length_append, String.length_toList] at this
    simp only [Int.ofNat_eq_natCast] at hl
    omega
  · exact ⟨b, ht.symm⟩

theorem lprop_suffix {t2 t1 s2 s1 : String} (h : t2 ++ t1 = s2 ++ s1)
    (hl : Int.ofNat t1.length > Int.ofNat s1.length) : s1.toList <:+ t1.toList := by
  have h' := congrArg String.toList h
  simp only [String.toList_append] at h'
  rcases List.append_eq_append_iff.mp h' with ⟨a, _, ht⟩ | ⟨b, _, hs⟩
  · exact ⟨a, ht.symm⟩
  · have := congrArg List.length hs
    simp only [List.length_append, String.length_toList] at this
    simp only [Int.ofNat_eq_natCast] at hl
    omega

theorem lprop_rest_prefix (t p : String) (hl : Int.ofNat t.length > Int.ofNat p.length) :
    ¬ stringSubstr t (Int.ofNat p.length) (Int.ofNat t.length - Int.ofNat p.length) = "" ∧
    Int.ofNat (stringSubstr t (Int.ofNat p.length)
      (Int.ofNat t.length - Int.ofNat p.length)).length > 0 := by
  have h := length_stringSubstr t (Int.ofNat p.length) (Int.ofNat t.length - Int.ofNat p.length)
  simp only [Int.ofNat_eq_natCast] at hl h ⊢
  simp only [show ¬ ((p.length : Int) < 0) by omega, ite_false] at h
  refine ⟨fun h0 => ?_, by omega⟩
  rw [h0] at h; simp at h; omega

theorem lprop_rest_suffix (t p : String) (hl : Int.ofNat t.length > Int.ofNat p.length) :
    ¬ stringSubstr t 0 (Int.ofNat t.length - Int.ofNat p.length) = "" ∧
    Int.ofNat (stringSubstr t 0 (Int.ofNat t.length - Int.ofNat p.length)).length > 0 := by
  have h := length_stringSubstr t 0 (Int.ofNat t.length - Int.ofNat p.length)
  simp only [Int.ofNat_eq_natCast] at hl h ⊢
  simp only [Int.lt_irrefl, ite_false] at h
  refine ⟨fun h0 => ?_, by omega⟩
  rw [h0] at h; simp at h; omega

open Lean Meta Elab Tactic in
/-- Proves cvc5's `concat_lprop` (and its `rev` form) from the equation and the comparison of
lengths among the hypotheses. -/
elab "lprop" : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← zetaReduce (← instantiateMVars decl.type)
    let some (tyS, lhs, rhs) := ty.eq? | continue
    unless tyS.isConstOf ``String do continue
    let ls := strComps lhs
    let rs := strComps rhs
    let hS ← Term.exprToSyntax decl.toExpr
    for rev in [false, true] do
      let (t1, tRest, s1, sRest) :=
        if rev then (ls.getLast!, ls.dropLast, rs.getLast!, rs.dropLast)
        else (ls.head!, ls.tail, rs.head!, rs.tail)
      let t1S ← Term.exprToSyntax t1
      let s1S ← Term.exprToSyntax s1
      let tRS ← Term.exprToSyntax (← strConcat tRest)
      let sRS ← Term.exprToSyntax (← strConcat sRest)
      let saved ← saveState
      try
        if rev then
          evalTactic (← `(tactic| (
            have lprop_h : $tRS ++ $t1S = $sRS ++ $s1S := by
              have h := $hS; str_lists at h ⊢; exact h
            have lprop_l : Int.ofNat ($t1S).length > Int.ofNat ($s1S).length := by assumption
            have lprop_e := eq_of_suffix (lprop_suffix lprop_h lprop_l))))
        else
          evalTactic (← `(tactic| (
            have lprop_h : $t1S ++ $tRS = $s1S ++ $sRS := by
              have h := $hS; str_lists at h ⊢; exact h
            have lprop_l : Int.ofNat ($t1S).length > Int.ofNat ($s1S).length := by assumption
            have lprop_e := eq_of_prefix (lprop_prefix lprop_h lprop_l))))
        evalTactic (← `(tactic| (
          have lprop_c : Int.ofNat ($t1S).length ≥ Int.ofNat ($s1S).length := Int.le_of_lt lprop_l
          rw [ite_eq_left lprop_c]
          first
          | exact ⟨lprop_e, lprop_rest_suffix _ _ lprop_l⟩
          | exact ⟨lprop_e, lprop_rest_prefix _ _ lprop_l⟩)))
        return
      catch _ => saved.restore
  throwError "lprop: no equation to propagate lengths from"

register_replay_rule CPC high << ("concat_lprop" ..) => by
  zeta_lets
  lprop >>

/-! ## Consuming a constant prefix

cvc5's `str-in-re-consume` drops a constant prefix `p` of the word and replaces the regex by
one for its derivative by `p`. The new regex is checked against our derivative by `p`
(`Re.inRe_consume`). -/

open Lean Meta Elab Tactic in
/-- Proves `InRe (p ++ w) r ↔ InRe w r'` for a constant `p` and concrete regexes. -/
elab "re_consume" : tactic => withMainContext do
  let t ← zetaReduce (← instantiateMVars (← getMainTarget))
  let some (lhs, rhs) := t.iff? | throwError "re_consume: not an equivalence"
  let (``InRe, #[s1, l1]) := lhs.getAppFnArgs | throwError "re_consume: not a membership"
  let (``InRe, #[s2, l2]) := rhs.getAppFnArgs | throwError "re_consume: not a membership"
  let .lit (.strVal c1) := (strComps s1).head!
    | throwError "re_consume: the word does not start with a constant"
  let c2 := match (strComps s2).head! with | .lit (.strVal c) => c | _ => ""
  unless c1.endsWith c2 do throwError "re_consume: the prefixes do not match"
  let p := (c1.dropEnd c2.length).copy
  let pS ← Term.exprToSyntax (mkStrLit p)
  let s1S ← Term.exprToSyntax s1
  let s2S ← Term.exprToSyntax s2
  let r1S ← Term.exprToSyntax (← reifyLang l1)
  let r2S ← Term.exprToSyntax (← reifyLang l2)
  evalTactic (← `(tactic| (
    zeta_lets
    rw [show $s1S = $pS ++ $s2S by str_lists]
    exact Re.inRe_consume $pS $s2S $r1S $r2S (by decide +kernel))))

register_replay_rule CPC high << ("str-in-re-consume" ..) => by re_consume >>

/-! ## Strings are opaque to replay's comparisons

Replay first tries to close a step by comparing the two sides of an equation up to `whnf`. On
strings that unfolds `String.append` and `String.length` into byte arrays (and `str.substr`
into slices), and the comparison takes time exponential in the depth of the terms. For the
sections that `open scoped LeanBatfish.Smt.StringReplay`, these three are irreducible: equations of
strings are proved through their lists of characters, and closed string terms are evaluated by
the kernel (`decide +kernel`). This changes only elaboration; the kernel unfolds definitions
regardless. It is scoped so that modules importing this one keep the usual reducibility. -/

end LeanBatfish.Smt

namespace LeanBatfish.Smt.StringReplay

set_option allowUnsafeReducibility true in
attribute [scoped irreducible] String.append String.length Crush.Replay.stringSubstr

end LeanBatfish.Smt.StringReplay
