import LeanBatfishLib

/-!
# A route map whose first clause denies a prefix list

`process_rejects`: a policy whose first statement is
`if (prefix list matches) then [return false] else ...` rejects every route whose network the
prefix list permits.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

theorem eval_named {ctx : Context} {st : State} {name : String} {l : RouteFilterList} (f : Nat)
    (hl : ctx.config.routeFilterLists.find? name = some l) :
    eval (f + 1) (.matchPrefixSet (.named name)) ctx st =
      .ok ({ value := l.permits ctx.original.network }, st) := by
  simp only [eval]
  show (match ctx.config.routeFilterLists.find? name with
    | some l => (pure { value := l.permits ctx.original.network } : PolicyM Result)
    | none => _) ctx st = _
  rw [hl]
  rfl

end FatTree.Trial

namespace FatTree.Trial
open LeanBatfish LeanBatfish.Policy

theorem exec_returnFalse {ctx : Context} {st : State} (f : Nat) :
    exec (f + 1) (.static .returnFalse) ctx st = .ok ({ ret := true, value := false }, st) := by
  simp only [exec, staticStatement]
  rfl

theorem execAll_single {ctx : Context} {st st' : State} {s : Statement} {r : Result} (f : Nat)
    (h : exec f s ctx st = .ok (r, st')) (hr : r.ret = true) :
    execAll (f + 1) #[s] ctx st = .ok (some r, st') := by
  simp only [execAll]
  simp [forIn, ForIn.forIn]
  simp only [bind, ReaderT.bind, StateT.bind, h]
  simp [hr, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]


theorem exec_traceable {ctx : Context} {st st' : State} {inner : Array Statement} {r : Result}
    (f : Nat) (h : execAll f inner ctx st = .ok (some r, st')) :
    exec (f + 1) (.traceable inner) ctx st = .ok (r, st') := by
  simp only [exec]
  simp only [bind, ReaderT.bind, StateT.bind, h]
  simp [Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem exec_ifThen {ctx : Context} {st st' st'' : State} {g : BooleanExpr} {ts fs : Array Statement}
    {gr r : Result} (f : Nat) (hg : eval f g ctx st = .ok (gr, st')) (hx : gr.exit = false)
    (h : execAll f (if gr.value then ts else fs) ctx st' = .ok (some r, st'')) :
    exec (f + 1) (.ifThen g ts fs) ctx st = .ok (r, st'') := by
  simp only [exec]
  simp only [bind, ReaderT.bind, StateT.bind, hg]
  simp [hx, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

  simp only [ReaderT.bind, bind, StateT.bind, h]
  rfl

theorem callPolicy_first {ctx : Context} {st st' : State} {p : RoutingPolicy} {s : Statement}
    {rest : List Statement} {r : Result} (f : Nat) (hs : p.statements.toList = s :: rest)
    (h : exec f s ctx st = .ok (r, st')) (hx : r.exit = false) (hr : r.ret = true) :
    callPolicy (f + 1) p ctx st = .ok ({ r with ret := false }, st') := by
  simp only [callPolicy]
  rw [← Array.forIn_toList, hs]
  simp only [List.forIn_cons]
  simp only [bind, ReaderT.bind, StateT.bind, h]
  simp [hx, hr, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]


theorem process_rejects {ctx : Context} {pol : RoutingPolicy} {out : Route} {name : String}
    {fs : Array Statement} {rest : List Statement} {l : RouteFilterList}
    (hs : pol.statements.toList =
      Statement.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] fs :: rest)
    (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) :
    ∀ o, Policy.process ctx pol out = .ok o → o.accepted = false := by
  intro o h
  have hc := callPolicy_first (ctx := ctx) (st := { output := out }) 255 hs
    (exec_ifThen 254 (eval_named 253 hl) rfl
      (by rw [hp]; exact execAll_single 253 (exec_traceable 252
        (execAll_single 251 (exec_returnFalse 250) rfl)) rfl)) rfl rfl
  unfold Policy.process at h
  have hc' : ((callPolicy policyFuel pol).run ctx |>.run { output := out }) = _ := hc
  rw [hc'] at h
  simp [bind, Except.bind, pure, Except.pure] at h
  rw [← h]

end FatTree.Trial
