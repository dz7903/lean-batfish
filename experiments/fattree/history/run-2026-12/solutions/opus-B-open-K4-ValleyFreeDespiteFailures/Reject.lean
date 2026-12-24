import LeanBatfish

/-!
# Import policies that reject a network outright

A small check on a routing policy: its first statement is a route-map clause that matches
the route's network against a prefix set and, on a match, returns *false*. Then the policy
rejects every route for a network the prefix set contains, whatever its other attributes
(`process_rejects`).
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

/-- Whether prefix set `ps` of configuration `c` contains network `n`, as `matchPrefixSet`
evaluates it. -/
def prefixSetHas (c : Configuration) (ps : PrefixSetExpr) (n : Prefix) : Bool :=
  match ps with
  | .explicit space => space.containsPrefix n
  | .named name =>
    match c.routeFilterLists.find? name with
    | some l => l.permits n
    | none => false

/-- Statements that return *false* at once. -/
def returnsFalse (ts : Array Statement) : Bool :=
  match ts.toList with
  | [.traceable inner] => match inner.toList with
    | [.static .returnFalse] => true
    | _ => false
  | _ => false

/-- The first statement of `p` rejects every route for network `n`. -/
def rejectsFirst (c : Configuration) (n : Prefix) (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | .ifThen (.matchPrefixSet ps) ts _ :: _ => prefixSetHas c ps n && returnsFalse ts
  | _ => false

theorem exec_returnFalse (k : Nat) (ctx : Context) (s : State) :
    exec (k + 1) (.static .returnFalse) ctx s = .ok ({ ret := true, value := false }, s) := by
  simp [exec, staticStatement]
  rfl

theorem execAll_returnFalse {inner : Array Statement}
    (h : inner.toList = [.static .returnFalse]) (k : Nat) (ctx : Context) (s : State) :
    execAll (k + 2) inner ctx s = .ok (some { ret := true, value := false }, s) := by
  have : inner = #[.static .returnFalse] := by
    cases inner; simp_all
  subst this
  simp [execAll, bind, ReaderT.bind, StateT.bind, exec_returnFalse]
  rfl

theorem exec_traceable {inner : Array Statement}
    (h : inner.toList = [.static .returnFalse]) (k : Nat) (ctx : Context) (s : State) :
    exec (k + 3) (.traceable inner) ctx s = .ok ({ ret := true, value := false }, s) := by
  simp only [exec]
  simp [bind, ReaderT.bind, StateT.bind, execAll_returnFalse h]
  rfl

theorem execAll_returnsFalse {ts : Array Statement} (h : returnsFalse ts = true) (k : Nat)
    (ctx : Context) (s : State) :
    execAll (k + 4) ts ctx s = .ok (some { ret := true, value := false }, s) := by
  unfold returnsFalse at h
  split at h
  · rename_i inner hts
    split at h
    · rename_i hin
      have : ts = #[.traceable inner] := by cases ts; simp_all
      subst this
      simp [execAll, bind, ReaderT.bind, StateT.bind, exec_traceable hin]
      rfl
    · cases h
  · cases h

theorem eval_prefixSet {c : Configuration} {ps : PrefixSetExpr} {n : Prefix}
    (h : prefixSetHas c ps n = true) (k : Nat) (ctx : Context) (hc : ctx.config = c)
    (hn : ctx.original.network = n) (s : State) :
    eval (k + 1) (.matchPrefixSet ps) ctx s = .ok ({ value := true }, s) := by
  subst hc hn
  have hr : (readThe Context : PolicyM Context) ctx s = Except.ok (ctx, s) := rfl
  unfold prefixSetHas at h
  simp only [eval]
  split at h
  · simp [Functor.map, StateT.map, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, hr, Except.map, h]
  · split at h
    · rename_i l hl
      simp [Functor.map, StateT.map, bind, ReaderT.bind, StateT.bind, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, hr, Except.bind, hl, h]; rfl
    · cases h

theorem exec_ifThen {c : Configuration} {n : Prefix} {ps : PrefixSetExpr} {ts fs : Array Statement}
    (hp : prefixSetHas c ps n = true) (ht : returnsFalse ts = true) (k : Nat) (ctx : Context)
    (hc : ctx.config = c) (hn : ctx.original.network = n) (s : State) :
    exec (k + 6) (.ifThen (.matchPrefixSet ps) ts fs) ctx s =
      .ok ({ ret := true, value := false }, s) := by
  simp only [exec]
  simp [bind, ReaderT.bind, StateT.bind, Except.bind, eval_prefixSet hp (k + 4) ctx hc hn s,
    execAll_returnsFalse ht (k + 1) ctx s]
  rfl

theorem callPolicy_rejects {c : Configuration} {n : Prefix} {p : RoutingPolicy}
    (h : rejectsFirst c n p = true) (k : Nat) (ctx : Context) (hc : ctx.config = c)
    (hn : ctx.original.network = n) (s : State) :
    ∃ s', callPolicy (k + 7) p ctx s = .ok ({ value := false }, s') := by
  unfold rejectsFirst at h
  split at h
  · rename_i ps ts fs rest hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, ht⟩ := h
    obtain ⟨name, ⟨l⟩⟩ := p
    simp only at hst
    subst hst
    simp only [callPolicy]
    simp [bind, ReaderT.bind, StateT.bind, Except.bind, exec_ifThen hp ht k ctx hc hn s]
    exact ⟨s, rfl⟩
  · cases h

/-- **A policy that rejects network `n` at once** rejects every route for `n`. -/
theorem process_rejects {c : Configuration} {n : Prefix} {p : RoutingPolicy}
    (h : rejectsFirst c n p = true) (ctx : Context) (hc : ctx.config = c)
    (hn : ctx.original.network = n) (out : Route) {o : Outcome}
    (ho : process ctx p out = .ok o) : o.accepted = false := by
  obtain ⟨s', hs'⟩ := callPolicy_rejects h (policyFuel - 7) ctx hc hn { output := out }
  have hf : policyFuel - 7 + 7 = policyFuel := by decide
  rw [hf] at hs'
  unfold process at ho
  simp [bind, Except.bind, StateT.run, ReaderT.run, hs', pure, Except.pure] at ho
  subst ho
  rfl

/-- The import policy of session `s` rejects every route for network `n` at once. -/
def importRejects (c : Configuration) (s : Bgp.Session) (n : Prefix) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some pol => rejectsFirst c n pol
  | none => false

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {n : Prefix}
    (h : importRejects c s n = true) {r y : Route} (hn : r.network = n)
    (hy : Bgp.importRoute c s r = .ok (some y)) : False := by
  unfold importRejects at h
  cases hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => rw [hpol] at h; cases h
  | some pol =>
    rw [hpol] at h
    unfold Bgp.importRoute at hy
    simp only [hpol, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hy
    repeat' split at hy
    all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at hy)
    rename_i _ _ ho hacc
    have := process_rejects h (Bgp.policyContext c s .in r) rfl hn _ ho
    rw [this] at hacc
    cases hacc

end FatTree.Trial
