import LeanBatfishLib

/-!
# A policy whose first statement rejects a prefix

The import policy `FROM-WAN` of the cores starts by rejecting the fabric's prefixes
(`match ip address prefix-list INTERNAL` → deny). The library's policy analysis
(`accepts_bound`) cannot express "everything but these prefixes", so this file proves
directly that such a policy rejects every route whose network its first statement denies,
whatever the route's other attributes.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy LeanBatfish.Model

/-- The first statement of `P` is `if (match prefix list) then [return false] else ...`, and
the prefix list permits `n`. -/
def firstRejects (c : Configuration) (n : Prefix) (P : RoutingPolicy) : Bool :=
  match P.statements.toList with
  | Statement.ifThen (.matchPrefixSet (.named name)) ts _ :: _ =>
    (match ts.toList with
      | [.traceable inner] =>
        (match inner.toList with
          | [.static .returnFalse] => true
          | _ => false)
      | _ => false) &&
    (match c.routeFilterLists.find? name with
      | some l => l.permits n
      | none => false)
  | _ => false

theorem firstRejects_shape {c : Configuration} {n : Prefix} {P : RoutingPolicy}
    (h : firstRejects c n P = true) :
    ∃ name fs rest l, P.statements.toList =
      Statement.ifThen (.matchPrefixSet (.named name))
        #[.traceable #[.static .returnFalse]] fs :: rest ∧
      c.routeFilterLists.find? name = some l ∧ l.permits n = true := by
  unfold firstRejects at h
  split at h
  · rename_i name ts fs rest hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i inner hts
      split at h1
      · rename_i hin
        split at h2
        · rename_i l hl
          refine ⟨name, fs, rest, l, ?_, hl, h2⟩
          rw [hst]
          have : ts = #[.traceable inner] := by
            cases ts; simp_all
          have : inner = #[.static .returnFalse] := by
            cases inner; simp_all
          simp_all
        · cases h2
      · cases h1
    · cases h1
  · cases h

theorem exec_first (ctx : Context) (s : State) (name : String) (fs : Array Statement)
    (l : RouteFilterList) (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) (k : Nat) :
    exec (k+5) (Statement.ifThen (BooleanExpr.matchPrefixSet (PrefixSetExpr.named name))
        #[Statement.traceable #[Statement.static StaticStatementType.returnFalse]] fs) ctx s
      = .ok ({ ret := true, value := false }, s) := by
  simp only [exec, eval, execAll, staticStatement]
  simp [bind, ReaderT.bind, StateT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
    ReaderT.pure, StateT.pure, Except.pure, Except.bind, hl, hp]

/-- A policy whose first statement rejects the route's network does not accept it. -/
theorem process_rejects {ctx : Context} {P : RoutingPolicy} {out : Route} {o : Outcome}
    (hc : firstRejects ctx.config ctx.original.network P = true)
    (h : process ctx P out = .ok o) : o.accepted = false := by
  obtain ⟨name, fs, rest, l, hst, hl, hp⟩ := firstRejects_shape hc
  have hfuel : policyFuel = 255 + 1 := rfl
  simp only [process, hfuel, callPolicy] at h
  rw [← Array.forIn_toList, hst] at h
  simp only [List.forIn_cons, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind,
    Except.bind] at h
  rw [show (255 = 250 + 5) from rfl, exec_first ctx _ name fs l hl hp] at h
  simp [pure, ReaderT.pure, StateT.pure, Except.pure] at h
  subst h; rfl

/-- The session `s` imports nothing for network `n`: its import policy is defined and its first
statement rejects `n`. -/
def importRejects (c : Configuration) (s : Bgp.Session) (n : Prefix) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some P => firstRejects c n P
  | none => false

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hc : importRejects c s x.network = true) (h : Bgp.importRoute c s x = .ok (some y)) :
    False := by
  unfold importRejects at hc
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    cases hca : Bgp.AsPath.containsAs attrs.asPath s.localAs <;>
      simp [hb, hca, pure, Except.pure, bind, Except.bind] at h
    cases hnh : x.nextHopIp? with
    | none => simp [hnh, throw, throwThe, MonadExceptOf.throw] at h
    | some nhip =>
      simp only [hnh] at h
      cases hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
      | none => rw [hpol] at hc; cases hc
      | some P =>
        rw [hpol] at hc h
        simp only at h
        cases ho : process (Bgp.policyContext c s .in x) P _ with
        | error e => rw [ho] at h; cases h
        | ok o =>
          have := process_rejects (ctx := Bgp.policyContext c s .in x) hc ho
          rw [ho] at h
          simp [this] at h

end FatTree.Trial
