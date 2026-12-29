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

/-- Substitute the variables that a hypothesis equates, as written, with a term (`x = e` or
`e = x`). Unlike `subst_vars`, it does not reduce the other hypotheses to look for equations,
which is slow on tests of literal regexes. -/
partial def substWritten (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, lhs, rhs) := ty.eq? then
      let ok (x e : Expr) : Bool := x.isFVar && !e.containsFVar x.fvarId!
      if ok lhs rhs || ok rhs lhs then
        if let some g' ← observing? (do return (← subst g d.fvarId)) then
          return ← substWritten g'
  return g

elab "subst_written" : tactic => do
  replaceMainGoal [← substWritten (← getMainGoal)]

/-- Generalize the postcondition of a goal `L.vc r Q E` (or `L.vcMain r Q E`,
`LinkRes.vcOf m L r Q E`) to a variable equal to it by `h`, so that unfolding the condition does
not copy the postcondition to every branch. -/
elab "fold_post " h:ident : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``LinkRes.vc || ty.isAppOf ``LinkRes.vcMain || ty.isAppOf ``LinkRes.vcOf do
    throwError "fold_post: the goal is not the verification condition of a link's residual"
  let q := ty.appFn!.appArg!
  let (_, g) ← goal.generalize #[{ expr := q, xName? := some `Q, hName? := some h.getId }]
  replaceMainGoal [g]

/-- Prove the verification condition of a link's residual, `L.vc r Q E` with `Q` a variable
equal to the postcondition by `h`: unfold it with the hypotheses on the route and the
definitions `ls` (`staged_vc`, `transfer_simp`), split it into one goal per branch, put the
postcondition back, and call the solver on what is left. -/
syntax "staged_prepare " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
syntax "staged_unfold " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| staged_unfold $hQ:ident [$ls,*]) => `(tactic| (
    staged_prepare $hQ [$ls,*]
    all_goals solve_vc))

/-- `staged_unfold` without the solver: the goals it would send to it. -/
macro_rules
  | `(tactic| staged_prepare $hQ:ident [$ls,*]) => `(tactic| (
    -- The residual's structure unfolds by definition; `simp` then works on the tests.
    dsimp only [LinkRes.vcOf, LinkRes.vc, LinkRes.vcMain, LinkRes.vcExport, preVc, LinkRes.vcImport, Tree.vcAcc,
      Tree.vc, Cond.holds, Act.apply, CSet.eval, CTest.holds, PTest.holds]
    simp only [$ls,*, staged_vc, transfer_simp, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra, LeanBatfish.Smt.closedCommunity, LeanBatfish.Smt.closedFilter, LeanBatfish.Smt.AsPath.render_nil,
      LeanBatfish.Smt.map_literal, List.map_cons, List.map_nil, LeanBatfish.Smt.prepend_literal, *]
    -- One goal per branch of the residual, its tests as hypotheses.
    all_goals split_vc
    all_goals subst $hQ
    -- Branches where nothing gets through, under a postcondition about what does.
    all_goals try (intro z hz; cases hz; done)
    all_goals try simp only [$ls,*, transfer_simp, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
      LeanBatfish.Smt.reduceClosedExtra, LeanBatfish.Smt.closedCommunity, LeanBatfish.Smt.closedFilter, Option.some.injEq, reduceCtorEq, forall_eq', forall_eq,
      false_implies, implies_true, exists_eq_left', exists_false, true_and, and_true, and_false,
      false_and, not_true_eq_false, not_false_eq_true, LeanBatfish.Smt.AsPath.render_nil,
      LeanBatfish.Smt.map_literal, List.map_cons, List.map_nil, LeanBatfish.Smt.prepend_literal,
      Option.map_none, Option.getD_none, *]
    all_goals add_path_facts
    all_goals path_lengths))

/-- Prove a triple about `transfer` on literal configurations and session: the link's residual
(`link_residual`), then its verification condition (`staged_unfold`). Fails where the resolver
does not handle the policies. -/
syntax "staged_route_vc" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| staged_route_vc []) => `(tactic| staged_route_vc [LeanBatfish.Smt.transfer])
  | `(tactic| staged_route_vc [$ls,*]) => `(tactic| (
    link_residual hQ
    staged_unfold hQ [$ls,*]))

/-- `route_vc` and `link_vc` first try the link's residual; where the resolver does not handle
the policies, or the goal is not about `transfer`, they run the interpreter by rewriting as
before. -/
macro_rules
  | `(tactic| route_vc [$ls,*]) => `(tactic| staged_route_vc [$ls,*])

macro_rules
  | `(tactic| link_vc) => `(tactic| staged_route_vc [])

end LeanBatfish.Staged
