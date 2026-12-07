import LeanBatfishLib.Smt.Transfer
import LeanBatfishLib.Smt.RegexEnum

/-!
# Checked regex reasoning for the verification conditions

`anch% "^…$"` writes an interface regex as `Regex.anchored X`. `regex_valuations` replaces
the solver's string reasoning about a rendered path `s` that an interface constrains: it
collects the Boolean atoms of the goal that depend on `s` (policy regexes on paths built from
`s`, loop checks through `AsPath.delimOcc_of_containsAs`), computes the values they take on
every string of `enum X`, and adds that `s` gives one of them, checked by `native_decide`
through `Regex.valuation_mem`. What is left is propositional.
-/

namespace LeanBatfish.Smt

open Lean Elab Meta Term Tactic LeanBatfish

/-- The items of a sequence, without the empty regexes the parser leaves. -/
partial def seqItems' : Regex → List Regex
  | .seq a b => seqItems' a ++ seqItems' b
  | .empty => []
  | r => [r.dropEmpty]

/-- An anchored regex `^X$`, as `Regex.anchored X`. -/
elab "anch% " s:str : term => do
  match Regex.parse s.getString with
  | .error e => throwError "regex {s}: {e}"
  | .ok r =>
    let items := seqItems' r
    match items.head?, items.getLast? with
    | some .start, some .finish =>
      let mid := (items.drop 1).dropLast
      let some first := mid.head? | throwError "regex {s}: empty between the anchors"
      let x := mid.tail.foldl Regex.seq first
      unless x.anchorFree do throwError "regex {s}: anchors inside"
      return mkApp (mkConst ``Regex.anchored) (toExpr x)
    | _, _ => throwError "regex {s}: expected ^…$"

/-- The subterms of `e` that are applications of one of `heads` and contain `s`. -/
partial def atomsOver (s : Expr) (heads : List Name) (e : Expr) (acc : Array Expr := #[]) :
    Array Expr :=
  let acc := if heads.any (e.isAppOfArity · 2) && (e.find? (· == s)).isSome && e != s &&
      !acc.contains e then acc.push e else acc
  match e with
  | .app f a => atomsOver s heads a (atomsOver s heads f acc)
  | .lam _ t b _ | .forallE _ t b _ => atomsOver s heads b (atomsOver s heads t acc)
  | .letE _ t v b _ => atomsOver s heads b (atomsOver s heads v (atomsOver s heads t acc))
  | .mdata _ b | .proj _ _ b => atomsOver s heads b acc
  | _ => acc

unsafe def evalValuations (e : Expr) : MetaM (List (List Bool)) :=
  evalExpr (List (List Bool)) (mkApp (mkConst ``List [levelZero]) (mkApp (mkConst ``List [levelZero]) (mkConst ``Bool))) e

@[implemented_by evalValuations]
opaque evalValuations' (e : Expr) : MetaM (List (List Bool))

elab "regex_valuations" : tactic => withMainContext do
  -- The interface: `Regex.find (Regex.anchored X) s = true`.
  let mut iface? : Option (Expr × Expr × Expr) := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isConstOf ``Bool.true && lhs.isAppOfArity ``Regex.find 2 &&
          lhs.appFn!.appArg!.isAppOfArity ``Regex.anchored 1 then
        iface? := some (d.toExpr, lhs.appFn!.appArg!.appArg!, lhs.appArg!)
  let some (hI, X, s) := iface? | return
  -- Loop checks on the path, decided on its rendering.
  if s.isAppOfArity ``LeanBatfish.AsPath.render 1 then
    let p := s.appArg!
    let mut es := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    let checks := es.foldl (fun acc e => appsOf ``LeanBatfish.Bgp.AsPath.containsAs 2 e acc) #[]
    for c in checks do
      unless c.appFn!.appArg! == p do continue
      let a ← Term.exprToSyntax c.appArg!
      let ps ← Term.exprToSyntax p
      evalTactic (← `(tactic|
        have := fun h => LeanBatfish.AsPath.delimOcc_of_containsAs (p := $ps) (a := $a) h))
      evalTactic (← `(tactic| simp only [LeanBatfish.Smt.reduceClosed] at this))
  withMainContext do
    let mut es := #[← instantiateMVars (← getMainTarget)]
    for d in ← getLCtx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    let atoms := es.foldl (fun acc e => atomsOver s [``Regex.find, ``LeanBatfish.AsPath.delimOcc] e acc) #[]
    let iLhs := mkApp2 (mkConst ``Regex.find) (mkApp (mkConst ``Regex.anchored) X) s
    let atoms := atoms.filter (· != iLhs)
    if atoms.isEmpty then return
    -- `f x` lists the atoms with `x` for `s`.
    let f ← withLocalDeclD `x (mkConst ``String) fun x => do
      let parts ← atoms.toList.mapM fun a => do
        return (← kabstract a s).instantiate1 x
      mkLambdaFVars #[x] (← mkListLit (mkConst ``Bool) parts)
    let enumL := mkApp (mkConst ``Regex.enum) X
    let wordTy ← mkAppM ``List #[mkConst ``Char]
    let g ← withLocalDeclD `w wordTy fun w => do
      mkLambdaFVars #[w] (mkApp f (← mkAppM ``String.ofList #[w]))
    let perL ← withLocalDeclD `L (← mkAppM ``List #[wordTy]) fun L => do
      mkLambdaFVars #[L] (← mkAppM ``List.eraseDups #[← mkAppM ``List.map #[g, L]])
    let mapped ← mkAppM ``Option.map #[perL, enumL]
    let vsE ← mkAppM ``Option.getD #[mapped, ← mkListLit (← mkAppM ``List #[mkConst ``Bool]) []]
    let vs ← evalValuations' vsE
    let V := toExpr vs
    let checkTy ← mkEq (mkApp3 (mkConst ``Regex.valuationsIn) X f V) (mkConst ``Bool.true)
    let hCheck ← mkFreshExprMVar checkTy
    let [] ← Tactic.run hCheck.mvarId! (evalTactic (← `(tactic| native_decide)))
      | throwError "native_decide left goals"
    let hp ← mkAppM ``LeanBatfish.AsPath.plain_render #[s.appArg!]
    let hV ← mkAppM ``Regex.valuation_mem #[hCheck, hp, hI]
    let g ← getMainGoal
    let (_, g) ← (← g.assert `hval (← inferType hV) hV).intro `hval
    replaceMainGoal [g]
  evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, or_false,
    List.cons.injEq, and_true] at $(mkIdent `hval):ident))

/-- Replace the regex and loop-check atoms by Boolean variables, so that what the solver sees
is propositional. -/
elab "abstract_path_atoms" : tactic => withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let atoms := es.foldl (fun acc e =>
    appsOf ``LeanBatfish.Bgp.AsPath.containsAs 2 e
      (appsOf ``LeanBatfish.AsPath.delimOcc 2 e (appsOf ``Regex.find 2 e acc))) #[]
  for a in atoms do
    let t ← Term.exprToSyntax a
    let b := mkIdent (← mkFreshUserName `b)
    evalTactic (← `(tactic| generalize $t:term = $b at *))

/-- Prove a verification condition of a link with checked proofs: `link_vc_prepare`, the
string reasoning by `regex_valuations` (checked by `native_decide`), and the solver on what is
left, propositional, with its proof reconstructed in Lean. -/
macro "link_vc_checked" : tactic => `(tactic| (
  link_vc_prepare
  all_goals regex_valuations
  all_goals abstract_path_atoms
  all_goals (set_option crush.trust "reconstruct" in crush)))

end LeanBatfish.Smt
