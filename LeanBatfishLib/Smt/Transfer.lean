import LeanBatfishLib.CBGraph.Transfer
import LeanBatfishLib.Smt.Unfold
import LeanBatfishLib.Smt.Eval
import LeanBatfishLib.Smt.Specs
import LeanBatfishLib.Smt.Regexes
import LeanBatfishLib.Smt.Communities
import LeanBatfishLib.Smt.AsPaths
import LeanBatfishLib.Smt.Lowerings
import LeanBatfishLib.Smt.Normalize
import LeanBatfishLib.Smt.PathLang
import LeanBatfishLib.Smt.Solve

/-!
# Verification conditions of a link

A route `r` held by router `u` goes to router `v` over a BGP session `s` (seen from `v`) by
`transfer`: `u`'s export, then `v`'s import. With literal configurations and session,
`transfer_unfold` runs the transfer on `r` as far as it goes without knowing `r`: the policy
interpreter on the concrete policies (`policy_unfold`), the lookups in the configurations
(`LeanBatfish.Smt.reduceClosed`), the regexes of AS-path lists (`resolve_regexes`), and what BGP does
to communities and AS paths (`LeanBatfish.Smt` lemmas). What is left is a program of `EvalM` whose
branches test `r`'s attributes, for `vcgen`.
-/

namespace LeanBatfish.Smt

open Lean Elab Meta Tactic LeanBatfish

/-- The literal regexes of `regexFind lit _` in `e`. -/
partial def regexLiterals (e : Expr) (acc : Array String := #[]) : Array String :=
  let acc := if e.isAppOfArity ``LeanBatfish.regexFind 2 then
      match e.appFn!.appArg! with
      | .lit (.strVal s) => if acc.contains s then acc else acc.push s
      | _ => acc
    else acc
  match e with
  | .app f a => regexLiterals a (regexLiterals f acc)
  | .lam _ t b _ | .forallE _ t b _ => regexLiterals b (regexLiterals t acc)
  | .letE _ t v b _ => regexLiterals b (regexLiterals v (regexLiterals t acc))
  | .mdata _ b | .proj _ _ b => regexLiterals b acc
  | _ => acc

unsafe def parseRegex (s : String) : MetaM Regex := do
  match Regex.parse s with
  | .ok r => return r
  | .error e => throwError "regex {s}: {e}"

/-- Rewrite each `regexFind lit s` of the goal to `Regex.find r s`, where `r` is what `lit`
parses to, checked by `native_decide`. -/
elab "resolve_regexes" : tactic => withMainContext do
  let goal ← getMainGoal
  let lits := regexLiterals (← instantiateMVars (← goal.getType))
  for lit in lits do
    let r ← match Regex.parse lit with
      | .ok r => pure r
      | .error e => throwError "regex {lit}: {e}"
    let rExpr := toExpr r
    let ty ← mkEq (mkApp2 (mkConst ``parsesTo) (toExpr lit) rExpr) (mkConst ``Bool.true)
    let hMVar ← mkFreshExprMVar ty
    let [] ← Tactic.run hMVar.mvarId! (evalTactic (← `(tactic| native_decide)))
      | throwError "native_decide left goals"
    let eq := mkApp3 (mkConst ``regexFind_of_parsesTo) (toExpr lit) rExpr hMVar
    let g ← getMainGoal
    let name ← mkFreshUserName `hre
    let (_, g') ← (← g.assert name (← inferType eq) eq).intro name
    replaceMainGoal [g']
    withMainContext do
      evalTactic (← `(tactic| simp only [$(mkIdent name):ident] at ⊢))
      evalTactic (← `(tactic| clear $(mkIdent name)))

/-- Split every hypothesis that is a conjunction into its parts. -/
partial def splitAnds (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``And 2 then
      let #[sub] ← g.cases d.fvarId | throwError "splitAnds: unexpected cases"
      return ← splitAnds sub.mvarId
  return g

elab "split_ands_at_hyps" : tactic => do
  replaceMainGoal [← splitAnds (← getMainGoal)]

/-- The subterms of `e` that are applications of `f` to `n` arguments and mention no bound
variable (a postcondition may be a function whose body has such applications). -/
partial def appsOf (f : Name) (n : Nat) (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity f n && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app g a => appsOf f n a (appsOf f n g acc)
  | .lam _ t b _ | .forallE _ t b _ => appsOf f n b (appsOf f n t acc)
  | .letE _ t v b _ => appsOf f n b (appsOf f n v (appsOf f n t acc))
  | .mdata _ b | .proj _ _ b => appsOf f n b acc
  | _ => acc

register_option smt.loops.regular : Bool := {
  defValue := true
  descr := "state that a path contains an AS (a loop check that holds) as a regular membership of \
    its rendering (`inRe_of_containsAs`) where the AS is a literal or one of a set, instead of an \
    equation between strings"
}

/-- Add what the solver needs to know about the AS paths of the goal: each rendering is plain
(`AsPath.plain_render`), and each loop check that holds puts the AS in the rendering between
delimiters: as a regular membership, when the AS is a literal or a hypothesis says that its string is
one of a set (`inRe_of_containsAs`), else by an equation (`AsPath.render_of_containsAs`). -/
elab "add_path_facts" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let renders := es.foldl (fun acc e => appsOf ``LeanBatfish.AsPath.render 1 e acc) #[]
  let checks := es.foldl (fun acc e => appsOf ``LeanBatfish.Bgp.AsPath.containsAs 2 e acc) #[]
  let regular := smt.loops.regular.get (← getOptions)
  for r in renders do
    let p ← Term.exprToSyntax r.appArg!
    evalTactic (← `(tactic| have := LeanBatfish.AsPath.plain_render $p))
  for c in checks do withMainContext do
    let p ← Term.exprToSyntax c.appFn!.appArg!
    let aE := c.appArg!
    let a ← Term.exprToSyntax aE
    if regular then
      if let some n := aE.nat? <|> aE.rawNatLit? then
        evalTactic (← `(tactic| have := fun h => LeanBatfish.Smt.inRe_of_containsAs (p := $p) (a := $a)
          (LeanBatfish.Smt.inRe_literal (s := $(quote (toString n))) (by decide)) h))
        return
      -- The regex that a hypothesis `Regex.find R (toString a) = true` gives.
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? | continue
        unless rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``LeanBatfish.Regex.find 2 do continue
        let str := lhs.appArg!
        unless (str.isAppOf ``toString || str.isAppOf ``Nat.repr) && str.appArg! == aE do continue
        let re ← Term.exprToSyntax lhs.appFn!.appArg!
        let h ← Term.exprToSyntax d.toExpr
        evalTactic (← `(tactic| have := fun h => LeanBatfish.Smt.inRe_of_containsAs (p := $p) (a := $a)
          (LeanBatfish.Smt.inRe_setRe (r := $re) (by decide +kernel) (LeanBatfish.Smt.plain_repr $a) $h) h))
        return
    evalTactic (← `(tactic|
      have := fun h => LeanBatfish.AsPath.render_of_containsAs (p := $p) (a := $a) h))
    evalTactic (← `(tactic| simp only [LeanBatfish.AsPath.EndsDelim,
      LeanBatfish.AsPath.StartsDelim, LeanBatfish.Smt.reduceClosed] at this))

/-- Replace the lengths of the AS paths that are variables, in the goal and the hypotheses, by
numbers of their own: the solver compares them and need not know what a length is. -/
elab "path_lengths" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let lens := es.foldl (fun acc e => appsOf ``LeanBatfish.AsPath.length 1 e acc) #[]
  for l in lens do
    if l.appArg!.isFVar then
      let t ← Term.exprToSyntax l
      evalTactic (← `(tactic| generalize $t = n at *))

/-- The hypothesis `atom = true` or `atom = false`, if there is one. -/
def findFact (atom : Expr) : MetaM (Option LocalDecl) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? then
      if lhs == atom && (rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false) then
        return some d
  return none

/-- Rewrite with the hypotheses that fix the membership of a community
(`cs.contains c = true`, `= false`), in the goal and in the other hypotheses that mention it, so
that conditions known from an interface fold away. -/
elab "simp_bool_hyps" : tactic => do
  let atoms ← withMainContext do
    let mut atoms : Array Expr := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if let some (t, lhs, rhs) := (← instantiateMVars d.type).eq? then
        if t.isConstOf ``Bool && lhs.isAppOfArity ``LeanBatfish.CommunitySet.contains 2 &&
            (rhs.isConstOf ``Bool.true || rhs.isConstOf ``Bool.false) && !atoms.contains lhs then
          atoms := atoms.push lhs
    return atoms
  for atom in atoms do
    if (← getUnsolvedGoals).isEmpty then return
    let hName ← mkFreshUserName `hc
    let found ← withMainContext do
      let some h ← findFact atom | return false
      replaceMainGoal [← (← getMainGoal).rename h.fvarId hName]
      return true
    unless found do continue
    withMainContext do
      let mut locs : Array Ident := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.userName == hName then continue
        let ty ← instantiateMVars d.type
        if (ty.find? (· == atom)).isSome then
          let n ← mkFreshUserName `hl
          replaceMainGoal [← (← getMainGoal).rename d.fvarId n]
          locs := locs.push (mkIdent n)
      withMainContext do
        evalTactic (← `(tactic| try simp only [$(mkIdent hName):ident, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq, reduceCtorEq, forall_eq', exists_eq', not_true_eq_false,
          false_implies, imp_false, not_false_eq_true] at $locs* ⊢))

/-- Turn a verification condition of a link, stated as a triple about `transfer` with literal
configurations and session, into conditions about the attributes of the route: run the transfer
symbolically, generate the conditions of its branches with `vcgen`, and simplify them. -/
macro "link_vc_prepare" : tactic => `(tactic| (
  simp only [LeanBatfish.Smt.transfer, transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed]
  resolve_regexes
  simp only [transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed]
  vcgen
  all_goals try simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq,
    false_implies] at *
  all_goals split_ands_at_hyps
  all_goals try subst_vars
  all_goals try simp only [transfer_simp, policy_unfold, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
    Option.some.injEq, exists_eq_left', reduceCtorEq, exists_false, true_and, and_true, and_false,
    false_and, and_imp, forall_eq', forall_eq, imp_false, not_true_eq_false,
    not_false_eq_true] at *
  all_goals try subst_vars
  all_goals simp_bool_hyps))

/-- Prove a verification condition of a link: `link_vc_prepare`, then the solver on each
condition, trusted (`Crush.crushSorry`). -/
macro "link_vc" : tactic => `(tactic| (
  link_vc_prepare
  all_goals add_path_facts
  all_goals path_lengths
  all_goals solve_vc))

end LeanBatfish.Smt
