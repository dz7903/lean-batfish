import LeanBatfishLib

/-!
# Routes from the WAN for internal prefixes are refused

The cores' import policy from the WAN (`FROM-WAN`) starts with `if (match INTERNAL) then
return false`: whatever else a route carries, if its network is in `INTERNAL` it is refused.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model Policy

set_option linter.unusedSimpArgs false

theorem eval_mps (f : Nat) (nm : String) (l : RouteFilterList) (ctx : Policy.Context) (st : State)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hperm : l.permits ctx.original.network = true) :
    eval (f+1) (.matchPrefixSet (.named nm)) ctx st = .ok ({ value := true }, st) := by
  simp [eval, hl, hperm, bind, ReaderT.bind, StateT.bind, read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, MonadReader.read, readThe, MonadReaderOf.read]

theorem execAll_rf (f : Nat) (ctx : Policy.Context) (st : State) :
    execAll (f+2) #[.static .returnFalse] ctx st = .ok (some { ret := true, value := false }, st) := by
  simp [execAll, exec, staticStatement, forIn, ForIn.forIn, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem execAll_tr (f : Nat) (ctx : Policy.Context) (st : State) :
    execAll (f+4) #[.traceable #[.static .returnFalse]] ctx st = .ok (some { ret := true, value := false }, st) := by
  simp [execAll, exec, staticStatement, forIn, ForIn.forIn, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem exec_if (f : Nat) (ctx : Policy.Context) (st : State) (g : BooleanExpr) (ts fs : Array Statement) (r : Result)
    (he : eval f g ctx st = .ok ({ value := true }, st)) (hx : execAll f ts ctx st = .ok (some r, st)) :
    exec (f+1) (.ifThen g ts fs) ctx st = .ok (r, st) := by
  simp [exec, he, hx, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind]

theorem process_rejects_first (ctx : Policy.Context) (P : RoutingPolicy) (nm : String)
    (l : RouteFilterList) (fs : Array Statement)
    (hP : P.statements = #[.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] fs])
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hperm : l.permits ctx.original.network = true)
    (out : Route) (o : Outcome) (h : Policy.process ctx P out = .ok o) : o.accepted = false := by
  unfold Policy.process at h
  have e3 := exec_if (250+4) ctx { output := out } _ _ fs _ (eval_mps _ nm l ctx { output := out } hl hperm)
    (execAll_tr 250 ctx { output := out })
  rw [show policyFuel = (250 + 4 + 1) + 1 by unfold policyFuel; rfl] at h
  simp only [callPolicy, hP] at h
  simp [e3, forIn, ForIn.forIn, bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, ReaderT.run, StateT.run] at h
  subst h; rfl

theorem importRoute_rejects (c : Configuration) (s : Bgp.Session) (x z : Route) (pn nm : String)
    (P : RoutingPolicy) (l : RouteFilterList) (fs : Array Statement)
    (hpn : s.localEnd.af.importPolicy = some pn) (hPf : c.routingPolicies.find? pn = some P)
    (hP : P.statements = #[.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] fs])
    (hl : c.routeFilterLists.find? nm = some l)
    (hperm : l.permits x.network = true)
    (h : Bgp.importRoute c s x = .ok (some z)) : False := by
  unfold Bgp.importRoute at h
  simp only [hpn, Option.bind_some, hPf] at h
  repeat' split at h
  all_goals simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, reduceCtorEq, Except.ok.injEq] at h
  all_goals try (simp only [bind, Except.bind] at h; split at h; · cases h
                 rename_i o ho
                 have := process_rejects_first (Bgp.policyContext c s .in x) P nm l fs hP hl hperm _ o ho
                 simp [this, pure, Except.pure] at h)

/-- The shape of a policy that first refuses the networks of a route-filter list. -/
def wanShape (sts : Array Statement) : Option String :=
  match sts.toList with
  | [.ifThen (.matchPrefixSet (.named nm)) ts _] =>
    match ts.toList with
    | [.traceable inner] =>
      match inner.toList with
      | [.static .returnFalse] => some nm
      | _ => none
    | _ => none
  | _ => none

theorem wanShape_spec {sts : Array Statement} {nm : String} (h : wanShape sts = some nm) :
    ∃ fs, sts = #[.ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs] := by
  unfold wanShape at h
  split at h
  · rename_i nm' ts fs heq
    split at h
    · rename_i inner heq2
      split at h
      · rename_i heq3
        cases h
        refine ⟨fs, ?_⟩
        rcases sts with ⟨l⟩
        simp only [List.toList_toArray] at heq
        subst heq
        rcases ts with ⟨t⟩
        simp only [List.toList_toArray] at heq2
        subst heq2
        rcases inner with ⟨i⟩
        simp only [List.toList_toArray] at heq3
        subst heq3
        rfl
      · cases h
    · cases h
  · cases h

/-- The session's import policy refuses the network `n` first. -/
def wanOk (c : Configuration) (s : Bgp.Session) (n : Prefix) : Bool :=
  match s.localEnd.af.importPolicy with
  | some pn => match c.routingPolicies.find? pn with
    | some P => match wanShape P.statements with
      | some nm => match c.routeFilterLists.find? nm with
        | some l => l.permits n
        | none => false
      | none => false
    | none => false
  | none => false

theorem importRoute_of_wanOk {c : Configuration} {s : Bgp.Session} {x z : Route}
    (hw : wanOk c s x.network = true) (h : Bgp.importRoute c s x = .ok (some z)) : False := by
  unfold wanOk at hw
  split at hw
  · rename_i pn hpn
    split at hw
    · rename_i P hPf
      split at hw
      · rename_i nm hs
        split at hw
        · rename_i l hl
          obtain ⟨fs, hP⟩ := wanShape_spec hs
          exact importRoute_rejects c s x z pn nm P l fs hpn hPf hP hl hw h
        · cases hw
      · cases hw
    · cases hw
  · cases hw

end FatTree.Open.K20.Trial
