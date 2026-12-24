import LeanBatfishLib

/-! The export policies of the fat tree accept every route unchanged. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- A policy that returns true. -/
def isReturnTrue (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

/-- A policy `if call c then exitAccept else exitReject`, `c` returning true in `cfg`. -/
def isAcceptAll (cfg : Configuration) (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.ifThen (.call c) ts fs] =>
    (match ts.toList, fs.toList with
     | [.static .exitAccept], [.static .exitReject] => true
     | _, _ => false) &&
    (match cfg.routingPolicies.find? c with
     | some q => isReturnTrue q
     | none => false)
  | _ => false

theorem callPolicy_acceptAll (f : Nat) (ctx : Context) (st : State) (name c qn : String)
    (hq : ctx.config.routingPolicies.find? c =
      some { name := qn, statements := #[Statement.static StaticStatementType.returnTrue] }) :
    ((callPolicy f.succ.succ.succ.succ.succ.succ { name, statements := #[.ifThen (.call c)
      #[.static .exitAccept] #[.static .exitReject]] }).run ctx).run st =
      .ok ({ value := true, exit := true }, st) := by
  rw [Policy.callPolicy.eq_2]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, List.toList_toArray]
  rw [Policy.exec.eq_3]
  rw [Policy.eval.eq_3]
  simp [Policy.lookupPolicy, hq, Policy.staticStatement, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rw [Policy.callPolicy.eq_2]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, List.toList_toArray]
  rw [Policy.exec.eq_2]
  simp [Policy.lookupPolicy, hq, Policy.staticStatement, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]
  rw [Policy.execAll.eq_2]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, List.toList_toArray]
  rw [Policy.exec.eq_2]
  simp [Policy.lookupPolicy, hq, Policy.staticStatement, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

theorem process_acceptAll {ctx : Context} {p : RoutingPolicy} (h : isAcceptAll ctx.config p = true)
    (pre : Route) : Policy.process ctx p pre = .ok { accepted := true, output := pre } := by
  obtain ⟨name, stmts⟩ := p
  unfold isAcceptAll at h
  simp only at h
  split at h
  next c ts fs hst =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    next hts hfs =>
      split at h2
      next q hq =>
        obtain ⟨qn, qs⟩ := q
        unfold isReturnTrue at h2
        simp only at h2
        split at h2
        next hqs =>
          have e1 : stmts = #[.ifThen (.call c) ts fs] := by
            cases stmts; simp_all
          have e2 : ts = #[.static .exitAccept] := by cases ts; simp_all
          have e3 : fs = #[.static .exitReject] := by cases fs; simp_all
          have e4 : qs = #[.static .returnTrue] := by cases qs; simp_all
          subst e1 e2 e3 e4
          unfold Policy.process
          rw [show policyFuel = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 250))))) from rfl]
          rw [callPolicy_acceptAll 250 ctx { output := pre } name c qn hq]
          rfl
        all_goals simp at h2
      all_goals simp at h2
    all_goals simp at h1
  all_goals simp at h

end FatTreeRF
