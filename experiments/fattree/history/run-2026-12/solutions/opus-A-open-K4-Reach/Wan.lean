import LeanBatfishLib

/-!
# A route map whose first clause rejects a prefix list

`process_rejects`: a policy made of one `If` that returns false when the route's network is
in a prefix list rejects such routes, whatever their other attributes.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The name of the prefix list of a policy of the form
`if prefix-list then [traceable [returnFalse]] else ...`. -/
def rejectShape (P : RoutingPolicy) : Option String :=
  match P.statements.toList with
  | [.ifThen (.matchPrefixSet (.named nm)) ts _] =>
    match ts.toList with
    | [.traceable inner] =>
      match inner.toList with
      | [.static .returnFalse] => some nm
      | _ => none
    | _ => none
  | _ => none

theorem rejectShape_eq {P : RoutingPolicy} {nm : String} (h : rejectShape P = some nm) :
    ∃ fs, P.statements = #[.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] fs] := by
  unfold rejectShape at h
  split at h
  next nm' ts fs heq =>
    split at h
    next inner heq2 =>
      split at h
      next heq3 =>
        cases h
        have e1 : P.statements = ⟨_⟩ := Array.toList_inj.mp heq
        have e2 : ts = ⟨_⟩ := Array.toList_inj.mp heq2
        have e3 : inner = ⟨_⟩ := Array.toList_inj.mp heq3
        subst e2 e3
        exact ⟨fs, e1⟩
      next => cases h
    next => cases h
  next => cases h

theorem eval_match {ctx : Context} {nm : String} {l : RouteFilterList} (s : State)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hperm : l.permits ctx.original.network = true) (n : Nat) :
    eval (n + 1) (.matchPrefixSet (.named nm)) ctx s = .ok ({ value := true }, s) := by
  rw [eval]
  simp [hl, hperm, read, readThe, MonadReader.read, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind,
    StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem execAll_returnFalse (ctx : Context) (s : State) (n : Nat) :
    execAll (n + 2) #[.static .returnFalse] ctx s = .ok (some { ret := true, value := false }, s) := by
  rw [execAll]
  simp [exec, staticStatement, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, forIn, ForIn.forIn]

theorem exec_traceable (ctx : Context) (s : State) (n : Nat) :
    exec (n + 3) (.traceable #[.static .returnFalse]) ctx s =
      .ok ({ ret := true, value := false }, s) := by
  rw [exec]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [show n + 2 = n + 2 from rfl, execAll_returnFalse]
  rfl

theorem execAll_traceable (ctx : Context) (s : State) (n : Nat) :
    execAll (n + 4) #[.traceable #[.static .returnFalse]] ctx s =
      .ok (some { ret := true, value := false }, s) := by
  rw [execAll]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, forIn, ForIn.forIn, exec_traceable]

theorem exec_if {ctx : Context} {nm : String} {l : RouteFilterList} (s : State)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hperm : l.permits ctx.original.network = true) (n : Nat) (fs : Array Statement) :
    exec (n + 5) (.ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs)
      ctx s = .ok ({ ret := true, value := false }, s) := by
  rw [exec]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, eval_match s hl hperm, execAll_traceable]

theorem process_rejects (ctx : Context) (P : RoutingPolicy) (out : Route) {nm : String}
    {l : RouteFilterList} (hP : rejectShape P = some nm)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hperm : l.permits ctx.original.network = true) :
    Policy.process ctx P out = .ok ⟨false, out⟩ := by
  obtain ⟨fs, hfs⟩ := rejectShape_eq hP
  unfold Policy.process
  rw [show policyFuel = 255 + 1 from rfl, callPolicy, hfs]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, ReaderT.run, StateT.run,
    StateT.pure, Except.pure, forIn, ForIn.forIn, exec_if _ hl hperm]

/-- A session whose import policy has the shape of `rejectShape` imports nothing for a network
in its prefix list. -/
theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {r : Route} {P : RoutingPolicy}
    {nm : String} {l : RouteFilterList}
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hshape : rejectShape P = some nm) (hl : c.routeFilterLists.find? nm = some l)
    (hperm : l.permits r.network = true) (hnh : r.nextHopIp?.isSome = true) :
    Bgp.importRoute c s r = .ok none := by
  unfold Bgp.importRoute
  rcases hb : r.bgp with _ | attrs
  · simp [hb, pure, Except.pure]
  by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
  · simp [hc, pure, Except.pure]
  rcases hn : r.nextHopIp? with _ | nh
  · rw [hn] at hnh; cases hnh
  · simp only [hc, hn, hP, bind, Except.bind, pure, Except.pure]
    rw [process_rejects _ _ _ hshape (by exact hl) (by exact hperm)]
    rfl

end FatTree.Open.K4.Proof
