import LeanBatfishLib

/-!
# The default export policy accepts every route unchanged

Batfish's Cisco peer export policy without a route map is
`If (Call common) [ExitAccept] [ExitReject]`, where the common export policy is `[ReturnTrue]`.
`process_accept_all` evaluates it symbolically: it accepts any route and leaves it unchanged.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Policy

/-- Unfolds the policy monad (`ReaderT`/`StateT`/`Except`) for symbolic evaluation: a simp set. -/
macro "msimp" : tactic => `(tactic| simp [ReaderT.run, StateT.run, forIn, bind, pure,
  ReaderT.bind, StateT.bind, Except.bind, ReaderT.pure, StateT.pure, Except.pure, get, set,
  modify, modifyGet, MonadState.get, MonadStateOf.get, MonadState.modifyGet,
  MonadStateOf.modifyGet, StateT.get, StateT.modifyGet, ReaderT.read, read, readThe,
  MonadReader.read, MonadReaderOf.read, getThe, MonadStateOf.set, StateT.set, liftM, monadLift,
  MonadLift.monadLift, StateT.lift, ReaderT.instMonadLift] at *)

theorem call_true (f : Nat) (ctx : Context) (s : State) (pc : RoutingPolicy)
    (hpc : pc.statements = #[.static .returnTrue]) :
    ((callPolicy (f+2) pc).run ctx).run s = .ok ({ value := true }, s) := by
  simp only [callPolicy, hpc, exec, staticStatement]
  msimp

theorem eval_call_true (f : Nat) (ctx : Context) (s : State) (pc : RoutingPolicy) (C : String)
    (hpc : pc.statements = #[.static .returnTrue])
    (hC : ctx.config.routingPolicies.find? C = some pc) :
    ((eval (f+3) (.call C)).run ctx).run s = .ok ({ value := true }, s) := by
  have h := call_true f ctx {s with callExprContext := true} pc hpc
  simp only [eval, lookupPolicy]
  msimp
  simp [hC]
  msimp
  simp [h]

theorem exec_if_accept (f : Nat) (ctx : Context) (s : State) (pc : RoutingPolicy) (C : String)
    (hpc : pc.statements = #[.static .returnTrue])
    (hC : ctx.config.routingPolicies.find? C = some pc) :
    ((exec (f+4) (.ifThen (.call C) #[.static .exitAccept] #[.static .exitReject])).run ctx).run s
      = .ok ({ value := true, exit := true }, s) := by
  have h := eval_call_true f ctx s pc C hpc hC
  simp only [exec, execAll, staticStatement]
  msimp
  simp [h]
  msimp

/-- The default peer export policy accepts any route unchanged. -/
theorem process_accept_all (ctx : Context) (pol pc : RoutingPolicy) (C : String) (pre : Route)
    (hpol : pol.statements = #[.ifThen (.call C) #[.static .exitAccept] #[.static .exitReject]])
    (hpc : pc.statements = #[.static .returnTrue])
    (hC : ctx.config.routingPolicies.find? C = some pc) :
    process ctx pol pre = .ok { accepted := true, output := pre } := by
  have h := exec_if_accept 251 ctx { output := pre } pc C hpc hC
  simp only [process, show policyFuel = 251 + 5 from rfl, callPolicy, hpol]
  msimp
  simp [h]
  msimp

/-- The shape of the default peer export policy: the name of the policy it calls. -/
def exportShape (pol : RoutingPolicy) : Option String :=
  match pol.statements.toList with
  | [.ifThen (.call C) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => some C
    | _, _ => none
  | _ => none

theorem exportShape_eq {pol : RoutingPolicy} {C : String} (h : exportShape pol = some C) :
    pol.statements = #[.ifThen (.call C) #[.static .exitAccept] #[.static .exitReject]] := by
  unfold exportShape at h
  split at h
  · rename_i C' ts fs hst
    split at h
    · rename_i hts hfs
      cases h
      rw [← Array.toList_inj]
      rw [hst]
      have : ts = #[.static .exitAccept] := by rw [← Array.toList_inj]; simpa using hts
      have h2 : fs = #[.static .exitReject] := by rw [← Array.toList_inj]; simpa using hfs
      subst this; subst h2; rfl
    · cases h
  · cases h

/-- The shape of the common export policy. -/
def trueShape (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

theorem trueShape_eq {pol : RoutingPolicy} (h : trueShape pol = true) :
    pol.statements = #[.static .returnTrue] := by
  unfold trueShape at h
  split at h
  · rename_i hst; rw [← Array.toList_inj, hst]
  · cases h

end FatTree.Sol
