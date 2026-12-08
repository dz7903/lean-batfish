import LeanBatfishLib.Smt.Staged.Link

/-!
# Tactics for the verification conditions of a link, by residual programs

`link_residual h` turns a goal `Triple (transfer cu cv s r) True Q E`, with literal
configurations and session, into the proposition `L.vc r Q' E` about the route, where `L` is the
link's residual, computed by compiled code (`resolveLink`) and checked by `native_decide`, and
`Q'` is a variable standing for the postcondition (`h : Q = Q'`), so that unfolding the
condition does not copy the postcondition to every branch.

`staged_link_vc` then unfolds the condition with the hypotheses on the route (`staged_vc`,
`transfer_simp`), puts the postcondition back, and calls the solver on what is left.
-/

namespace LeanBatfish.Staged

open Lean Elab Meta Tactic LeanBatfish

/-- The values of the closed terms a file's links mention (configurations, sessions),
evaluated once: by the term's hash, with the term to tell collisions. -/
initialize termCache : IO.Ref (Std.HashMap UInt64 (Expr × NonScalar)) ← IO.mkRef {}

/-- A constant of the current file whose definition is exactly the closed term `e`, if `e` is
not a constant already. Proofs that unfold a configuration or a session into the goal then
evaluate the constant, not the literal. -/
def refold (e : Expr) : MetaM Expr := do
  if e.isConst || e.hasFVar || e.hasMVar then return e
  let h := e.hash
  let found := (← getEnv).constants.map₂.foldl (init := none) fun acc n info =>
    match acc, info with
    | some n, _ => some n
    | none, .defnInfo d =>
      if d.levelParams.isEmpty && d.value.hash == h && d.value == e then some n else none
    | none, _ => none
  return match found with
    | some n => mkConst n
    | none => e

/-- The value of a closed term of type `α`, evaluated once per file: a constant by its
compiled definition, another term by `evalExpr`. -/
unsafe def evalCached (α : Type) (ty : Expr) (e : Expr) : MetaM α := do
  let key := e.hash
  if let some (e', v) := (← termCache.get).get? key then
    if e' == e then return unsafeCast v
  let v ← match e with
    | .const n [] => evalConst α n
    | _ => evalExpr α ty e
  termCache.modify (·.insert key (e, unsafeCast v))
  return v

/-- The residual of the link of `cu`, `cv` and `s`, for a route of network `net` if given,
computed by the compiled resolver on the values of the terms. -/
unsafe def evalLinkRes (net : Option Expr) (cu cv s : Expr) : MetaM LinkRes := do
  let cfg := mkConst ``Configuration
  let cuV ← evalCached Configuration cfg cu
  let cvV ← evalCached Configuration cfg cv
  let sV ← evalCached Bgp.Session (mkConst ``Bgp.Session) s
  let netV ← net.mapM (evalCached Prefix (mkConst ``Prefix))
  return resolveLink netV cuV cvV sV

@[implemented_by evalLinkRes]
opaque evalLinkRes' (net : Option Expr) (cu cv s : Expr) : MetaM LinkRes

/-- The first subterm of `e` that is `transfer cu cv s r` or `transferMain cu cv s r`. -/
def findTransfer (e : Expr) : Option Expr :=
  e.find? fun t => t.isAppOfArity ``LeanBatfish.Smt.transfer 4 ||
    t.isAppOfArity ``LeanBatfish.Smt.transferMain 4

/-- The network of route `r`, when it is a closed term the context fixes: the network field of
a route written as a structure, or the right-hand side of a hypothesis `r.network = p`. With
it, a proof of `r.network = p`. -/
def knownNetwork (r : Expr) : MetaM (Option (Expr × Expr)) := do
  let closed (p : Expr) : Bool := !p.hasFVar && !p.hasMVar
  let rW ← whnfR r
  if rW.isAppOf ``Route.mk && rW.getAppNumArgs ≥ 1 then
    let p := rW.getAppArgs[0]!
    if closed p then
      let ty ← mkEq (← mkAppM ``Route.network #[r]) p
      return some (p, ← mkExpectedTypeHint (← mkEqRefl p) ty)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, lhs, rhs) := (← instantiateMVars d.type).eq? then
      if lhs.isAppOfArity ``Route.network 1 && lhs.appArg! == r && closed rhs then
        return some (rhs, d.toExpr)
  return none

/-- Replace a triple about `transfer` on literal configurations and session by the verification
condition of the link's residual, with the postcondition as a variable equal to it by `h`.
Fails if the resolver does not handle the policies. -/
elab "link_residual " h:ident : tactic => withMainContext do
  unless smt.staged.get (← getOptions) do
    throwError "link_residual: disabled by the option `smt.staged`"
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some t := findTransfer tgt
    | trace[smt.staged] "no `transfer` in the goal"
      throwError "link_residual: no `transfer` in the goal"
  let args := t.getAppArgs
  let r := args[3]!
  let net ← knownNetwork r
  let cu ← refold args[0]!
  let cv ← refold args[1]!
  let s ← refold args[2]!
  let L ← evalLinkRes' (net.map (·.1)) cu cv s
  unless L.supported do
    trace[smt.staged] "unsupported: {repr L}"
    throwError "link_residual: the resolver does not handle a construct of the policies"
  trace[smt.staged] "residual of {t.getAppFn}"
  let netE ← match net with
    | some (p, _) => mkAppM ``Option.some #[p]
    | none => mkAppOptM ``Option.none #[mkConst ``Prefix]
  let res := mkApp4 (mkConst ``resolveLink) netE cu cv s
  let lit := toExpr L
  let hMVar ← mkFreshExprMVar (← mkEq res lit)
  let [] ← Tactic.run hMVar.mvarId! (evalTactic (← `(tactic| native_decide)))
    | throwError "link_residual: native_decide left goals"
  let hn ← match net with
    | some (_, hp) => mkAppM ``net_some #[hp]
    | none => mkAppM ``net_none #[r]
  let thm := if t.isAppOf ``LeanBatfish.Smt.transferMain then ``main_triple else ``link_triple
  let pf ← mkAppM thm #[hMVar, hn]
  let [g] ← goal.apply pf | throwError "link_residual: unexpected goals"
  let ty ← instantiateMVars (← g.getType)
  -- `LinkRes.vc L r Q E`: keep `Q` folded.
  let q := ty.appFn!.appArg!
  let (_, g) ← g.generalize #[{ expr := q, xName? := some `Q, hName? := some h.getId }]
  replaceMainGoal [g]

/-- `regexFound lit s` when `lit` parses to `r`. -/
theorem regexFound_of_parsesTo {lit : String} {r : Regex} (h : LeanBatfish.Smt.parsesTo lit r = true)
    (s : String) : regexFound lit s = r.find s := by
  simp [regexFound, LeanBatfish.Smt.parse_of_parsesTo h]

/-- The literal regexes of `regexFound lit _` in `e`. -/
partial def foundLiterals (e : Expr) (acc : Array String := #[]) : Array String :=
  let acc := if e.isAppOfArity ``regexFound 2 then
      match e.appFn!.appArg! with
      | .lit (.strVal s) => if acc.contains s then acc else acc.push s
      | _ => acc
    else acc
  match e with
  | .app f a => foundLiterals a (foundLiterals f acc)
  | .lam _ t b _ | .forallE _ t b _ => foundLiterals b (foundLiterals t acc)
  | .letE _ t v b _ => foundLiterals b (foundLiterals v (foundLiterals t acc))
  | .mdata _ b | .proj _ _ b => foundLiterals b acc
  | _ => acc

/-- Rewrite each `regexFound lit s` of the goal to `Regex.find r s`, where `r` is what `lit`
parses to, checked by `native_decide`. -/
elab "resolve_found" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut lits := foundLiterals (← instantiateMVars (← goal.getType))
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      lits := foundLiterals (← instantiateMVars d.type) lits
  for lit in lits do
    let r ← match Regex.parse lit with
      | .ok r => pure r
      | .error e => throwError "regex {lit}: {e}"
    let rExpr := toExpr r
    let ty ← mkEq (mkApp2 (mkConst ``LeanBatfish.Smt.parsesTo) (toExpr lit) rExpr) (mkConst ``Bool.true)
    let hMVar ← mkFreshExprMVar ty
    let [] ← Tactic.run hMVar.mvarId! (evalTactic (← `(tactic| native_decide)))
      | throwError "native_decide left goals"
    let eq := mkApp3 (mkConst ``regexFound_of_parsesTo) (toExpr lit) rExpr hMVar
    let g ← getMainGoal
    let name ← mkFreshUserName `hre
    let (_, g') ← (← g.assert name (← inferType eq) eq).intro name
    replaceMainGoal [g']
    withMainContext do
      evalTactic (← `(tactic| simp only [$(mkIdent name):ident] at *))
      evalTactic (← `(tactic| clear $(mkIdent name)))

/-- Split a verification condition into its branches: conjunctions into goals, implications
into hypotheses, and a conditional at the top of the goal into its two cases. -/
partial def splitVc (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``And 2 then
    let gs ← g.apply (mkConst ``And.intro)
    return (← gs.mapM splitVc).flatten
  else if t.isArrow then
    let (_, g') ← g.intro1
    splitVc g'
  else if t.isAppOfArity ``ite 5 then
    let c := t.getArg! 1
    let inst := t.getArg! 2
    let a := t.getArg! 3
    let b := t.getArg! 4
    let (pos, neg) ← g.byCases c
    let gp ← pos.mvarId.withContext do
      let pf ← mkAppOptM ``if_pos #[c, inst, mkFVar pos.fvarId, none, a, b]
      pos.mvarId.replaceTargetEq a pf
    let gn ← neg.mvarId.withContext do
      let pf ← mkAppOptM ``if_neg #[c, inst, mkFVar neg.fvarId, none, a, b]
      neg.mvarId.replaceTargetEq b pf
    return (← splitVc gp) ++ (← splitVc gn)
  else
    return [g]

elab "split_vc" : tactic => do
  replaceMainGoal (← splitVc (← getMainGoal))

/-- Prove a triple about `transfer` on literal configurations and session: the link's residual
(`link_residual`), its verification condition unfolded with the hypotheses on the route and the
definitions `ls`, and the solver on what is left. Fails where the resolver does not handle the
policies. -/
syntax "staged_route_vc" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| staged_route_vc []) => `(tactic| staged_route_vc [LeanBatfish.Smt.transfer])
  | `(tactic| staged_route_vc [$ls,*]) => `(tactic| (
    link_residual hQ
    simp only [$ls,*, staged_vc, transfer_simp, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra, LeanBatfish.Smt.AsPath.render_nil,
      LeanBatfish.Smt.map_literal, List.map_cons, List.map_nil, LeanBatfish.Smt.prepend_literal, *]
    -- One goal per branch of the residual, its tests as hypotheses.
    all_goals split_vc
    all_goals subst hQ
    all_goals try simp only [$ls,*, transfer_simp, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra, Option.some.injEq, reduceCtorEq, forall_eq', forall_eq,
      false_implies, implies_true, exists_eq_left', exists_false, true_and, and_true, and_false,
      false_and, not_true_eq_false, not_false_eq_true, LeanBatfish.Smt.AsPath.render_nil,
      LeanBatfish.Smt.map_literal, List.map_cons, List.map_nil, LeanBatfish.Smt.prepend_literal,
      Option.map_none, Option.getD_none, *]
    all_goals resolve_found
    all_goals add_path_facts
    all_goals crush))

/-- `route_vc` and `link_vc` first try the link's residual; where the resolver does not handle
the policies, or the goal is not about `transfer`, they run the interpreter by rewriting as
before. -/
macro_rules
  | `(tactic| route_vc [$ls,*]) => `(tactic| staged_route_vc [$ls,*])

macro_rules
  | `(tactic| link_vc) => `(tactic| staged_route_vc [])

end LeanBatfish.Staged
