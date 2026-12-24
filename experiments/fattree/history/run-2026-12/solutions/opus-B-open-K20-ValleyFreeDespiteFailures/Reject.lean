import LeanBatfishLib

/-!
# A policy whose first clause rejects a network

A Cisco route map whose first clause is `deny` on a prefix list becomes a policy whose first
statement is `if (match prefix list) then [return false] else ...`. Such a policy rejects every
route whose network the prefix list permits, whatever its other attributes; so does a BGP
import through it.
-/

namespace FatTree.Open.K20.VF

open LeanBatfish LeanBatfish.Policy

/-- The statement `if (match prefix list nm) then [return false] else ...`. -/
def rejectShape : Statement → Option String
  | .ifThen (.matchPrefixSet (.named nm)) ⟨[.traceable ⟨[.static .returnFalse]⟩]⟩ _ => some nm
  | _ => none

theorem rejectShape_eq {st : Statement} {nm : String} (h : rejectShape st = some nm) :
    ∃ fs, st = .ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs := by
  unfold rejectShape at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

/-- The policy's first statement rejects the routes for network `n`. -/
def rejectFirst (c : Configuration) (pol : RoutingPolicy) (n : Prefix) : Bool :=
  match pol.statements.toList with
  | st :: _ => match rejectShape st with
    | some nm => match c.routeFilterLists.find? nm with
      | some l => l.permits n
      | none => false
    | none => false
  | [] => false


theorem eval_matchNamed (n : Nat) (ctx : Context) (s : State) (nm : String) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) :
    (eval (n+1) (.matchPrefixSet (.named nm))) ctx s = .ok ({value := true}, s) := by
  simp [eval, hl, hp, bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read,
    ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, readThe, MonadReaderOf.read]

theorem exec_rejectIf (n : Nat) (ctx : Context) (s : State) (nm : String) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) (fs : Array Statement) :
    (exec (n+5) (.ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs))
      ctx s = .ok ({ret := true, value := false}, s) := by
  have h1 := eval_matchNamed (n+3) ctx s nm l hl hp
  have h2 : (execAll (n+4) #[.traceable #[.static .returnFalse]]) ctx s =
      .ok (some {ret := true, value := false}, s) := rfl
  simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, ReaderT.bind, StateT.bind, bind,
    Except.bind, h2]
  rfl

theorem callPolicy_rejectIf (ctx : Context) (s : State) (nm : String) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) (fs : Array Statement) (rest : List Statement)
    (name : String) :
    (callPolicy 256 ⟨name, ⟨.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] fs :: rest⟩⟩) ctx s = .ok ({value := false}, s) := by
  have h1 := exec_rejectIf 250 ctx s nm l hl hp fs
  simp only [callPolicy]
  simp only [List.forIn_toArray, List.forIn_cons, bind, ReaderT.bind, StateT.bind, Except.bind, h1]
  rfl

theorem process_rejectFirst {ctx : Context} {pol : RoutingPolicy} {out : Route}
    (h : rejectFirst ctx.config pol ctx.original.network = true) :
    process ctx pol out = .ok { accepted := false, output := out } := by
  obtain ⟨name, ⟨sts⟩⟩ := pol
  cases sts with
  | nil => simp [rejectFirst] at h
  | cons st rest =>
    unfold rejectFirst at h
    simp only at h
    cases hs : rejectShape st with
    | none => simp [hs] at h
    | some nm =>
      rw [hs] at h
      simp only at h
      cases hl : ctx.config.routeFilterLists.find? nm with
      | none => simp [hl] at h
      | some l =>
        rw [hl] at h
        simp only at h
        obtain ⟨fs, rfl⟩ := rejectShape_eq hs
        have := callPolicy_rejectIf ctx { output := out } nm l hl h fs rest name
        simp only [process, policyFuel, StateT.run, ReaderT.run, bind, Except.bind, this,
          pure, Except.pure]
        rfl

/-- A BGP import through such a policy, of a route with a next-hop address, gives no route. -/
theorem importRoute_rejectFirst {c : Configuration} {s : Bgp.Session} {r : Route}
    {pol : RoutingPolicy} (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hrej : rejectFirst c pol r.network = true) (hnh : r.nextHopIp?.isSome = true) :
    Bgp.importRoute c s r = .ok none := by
  unfold Bgp.importRoute
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  cases hb : r.bgp with
  | none => rfl
  | some attrs =>
    simp only
    cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hn : r.nextHopIp? with
      | none => simp [hn] at hnh
      | some nh =>
        simp only [hpol, process_rejectFirst (ctx := Bgp.policyContext c s .in r) hrej]
        rfl
