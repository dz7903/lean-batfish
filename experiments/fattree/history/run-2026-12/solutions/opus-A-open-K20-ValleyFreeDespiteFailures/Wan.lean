import LeanBatfishLib

/-!
# Import policies that start by refusing a prefix list

The WAN import policy of the cores (`FROM-WAN`) starts with `deny` for the prefix list
`INTERNAL`, which covers the destination. Whatever the rest of the route, such a policy
rejects a route whose network the list permits.
-/

namespace LeanBatfish.Model

open Policy

theorem eval_mps (f : Nat) (n : String) (ctx : Context) (s : State) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? n = some l)
    (hp : l.permits ctx.original.network = true) :
    eval (f+1) (.matchPrefixSet (.named n)) ctx s = .ok ({ value := true }, s) := by
  simp only [eval]
  have hr : (readThe Context : PolicyM Context) ctx s = Except.ok (ctx, s) := rfl
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, hr, hl, hp]
  rfl

theorem exec_if (f : Nat) (n : String) (fs : Array Statement) (ctx : Context) (s : State) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? n = some l)
    (hp : l.permits ctx.original.network = true) :
    exec (f+6) (.ifThen (.matchPrefixSet (.named n)) #[.traceable #[.static .returnFalse]] fs) ctx s
      = .ok ({ ret := true, value := false }, s) := by
  simp only [exec]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, eval_mps (f+4) n ctx s l hl hp]
  simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceIte]
  simp only [execAll, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, exec, staticStatement]
  rfl

theorem process_rejects (ctx : Context) (P : RoutingPolicy) (out : Route) (n : String)
    (fs : Array Statement) (l : RouteFilterList)
    (hst : P.statements = #[.ifThen (.matchPrefixSet (.named n))
        #[.traceable #[.static .returnFalse]] fs])
    (hl : ctx.config.routeFilterLists.find? n = some l)
    (hp : l.permits ctx.original.network = true) (o : Outcome)
    (h : process ctx P out = .ok o) : o.accepted = false := by
  have hc : callPolicy (249 + 6 + 1) P ctx { output := out } =
      .ok ({ value := false }, { output := out }) := by
    simp only [callPolicy, hst, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind, exec_if 249 n fs ctx _ l hl hp]
    rfl
  unfold process at h
  have : policyFuel = 249 + 6 + 1 := rfl
  rw [this] at h
  simp only [ReaderT.run, StateT.run, bind, Except.bind, hc, pure, Except.pure] at h
  cases h
  rfl

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {r : Route} {P : RoutingPolicy}
    {n : String} {fs : Array Statement} {l : RouteFilterList}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hst : P.statements = #[.ifThen (.matchPrefixSet (.named n))
        #[.traceable #[.static .returnFalse]] fs])
    (hl : c.routeFilterLists.find? n = some l) (hp : l.permits r.network = true)
    (y : Route) : Bgp.importRoute c s r ≠ .ok (some y) := by
  intro h
  unfold Bgp.importRoute at h
  simp only [hpol, bind, Except.bind, pure, Except.pure] at h
  split at h
  · rename_i attrs _
    split at h
    · cases h
    · split at h
      · split at h
        · cases h
        · rename_i o ho
          have := process_rejects (Bgp.policyContext c s .in r) P _ n fs l hst hl hp o ho
          simp [this] at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
  · cases h

end LeanBatfish.Model
