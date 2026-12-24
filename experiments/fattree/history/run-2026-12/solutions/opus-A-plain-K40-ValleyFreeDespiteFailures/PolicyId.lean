import LeanBatfishLib

/-! The export policies of the `plain` fat tree accept every route unchanged. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The shape of a peer export policy: `if (call common) then exitAccept else exitReject`, with
`common` a policy that returns true. -/
def expShape (c : Configuration) (stmts : Array Statement) : Bool :=
  match stmts.toList with
  | [.ifThen (.call n) ts fs] =>
    (match ts.toList, fs.toList with
      | [.static .exitAccept], [.static .exitReject] => true
      | _, _ => false) &&
    (match c.routingPolicies.find? n with
      | some q => (match q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false)
      | none => false)
  | _ => false

theorem exec_static (fuel : Nat) (t : StaticStatementType) :
    exec (fuel + 1) (.static t) = staticStatement t := rfl

theorem exec_ifThen (fuel : Nat) (g : BooleanExpr) (ts fs : Array Statement) :
    exec (fuel + 1) (.ifThen g ts fs) = (do
      let g ← eval fuel g
      if g.exit then return g
      match ← execAll fuel (if g.value then ts else fs) with
      | some r => pure r
      | none => pure { fallThrough := true }) := rfl

theorem eval_call (fuel : Nat) (name : String) :
    eval (fuel + 1) (.call name) = (do
      match ← lookupPolicy name with
      | none => modify ({ · with error := true }); return { value := false }
      | some p =>
        let s ← get
        modify ({ · with callExprContext := true })
        let r ← callPolicy fuel p
        modify ({ · with callExprContext := s.callExprContext,
                         localDefaultAction := s.localDefaultAction })
        return { r with ret := false }) := rfl

theorem process_expShape {ctx : Context} {P : RoutingPolicy}
    (h : expShape ctx.config P.statements = true) (b : Route) :
    Policy.process ctx P b = .ok { accepted := true, output := b } := by
  unfold expShape at h
  split at h
  next n ts fs hst =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1 <;> try cases h1
    next hts hfs =>
    split at h2 <;> try cases h2
    next q hq =>
    split at h2 <;> try cases h2
    next hq2 =>
    obtain ⟨pn, ⟨stmts⟩⟩ := P
    obtain ⟨qn, ⟨qs⟩⟩ := q
    obtain ⟨ts⟩ := ts
    obtain ⟨fs⟩ := fs
    simp only at hst hq2 hts hfs
    subst hst hq2 hts hfs
    unfold Policy.process
    rw [show policyFuel = 252 + 1 + 1 + 1 + 1 from rfl]
    simp [callPolicy, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, exec_ifThen, exec_static, eval_call, execAll, lookupPolicy, hq, staticStatement, bind_pure_comp, ReaderT.run, StateT.run, bind, pure, ReaderT.bind, StateT.bind, Except.bind, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.read, read, MonadReaderOf.read, liftM, monadLift, MonadLift.monadLift, ReaderT.instMonadLift, readThe, StateT.modifyGet]
  · cases h

end FatTree.Plain.K40.Proof
