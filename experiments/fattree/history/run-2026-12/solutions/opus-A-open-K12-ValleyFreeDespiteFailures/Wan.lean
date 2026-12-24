import LeanBatfishLib

/-!
# A policy whose first clause denies a network

`firstDenies c pol n`: the first statement of `pol` is `if (network in prefix list) then
return false`, and the prefix list contains `n`. Then the policy rejects every route for `n`,
whatever its other attributes; in particular an import over such a policy gives no route.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem bind_run {α β : Type} (x : PolicyM α) (f : α → PolicyM β) (ctx : Context) (s : State)
    (a : α) (s' : State) (h : x ctx s = .ok (a, s')) : (x >>= f) ctx s = f a ctx s' := by
  show (do let (a, s) ← x ctx s; f a ctx s : EvalM (β × State)) = _
  rw [h]; rfl

theorem L1 (f : Nat) (ctx : Context) (s : State) :
    execAll (f+2) #[.static .returnFalse] ctx s = .ok (some {ret := true, value := false}, s) := by
  simp [execAll, exec, staticStatement]
  rfl

theorem L2 (f : Nat) (ctx : Context) (s : State) :
    exec (f+3) (.traceable #[.static .returnFalse]) ctx s = .ok ({ret := true, value := false}, s) := by
  simp only [exec]
  simp [L1]
  rfl

theorem L3 (f : Nat) (ctx : Context) (s : State) :
    execAll (f+4) #[.traceable #[.static .returnFalse]] ctx s = .ok (some {ret := true, value := false}, s) := by
  simp only [execAll]
  simp [L2]
  rfl

theorem L4 (f : Nat) (ctx : Context) (s : State) (name : String) (l : RouteFilterList)
    (hfind : ctx.config.routeFilterLists.find? name = some l) (hp : l.permits ctx.original.network = true) :
    eval (f+1) (.matchPrefixSet (.named name)) ctx s = .ok ({value := true}, s) := by
  simp only [eval]
  change (match ctx.config.routeFilterLists.find? name with
    | some l => (pure { value := l.permits ctx.original.network } : PolicyM Result)
    | none => _) ctx s = _
  rw [hfind]
  show (pure { value := l.permits ctx.original.network } : PolicyM Result) ctx s = _
  rw [hp]
  rfl

theorem L5 (f : Nat) (ctx : Context) (s : State) (name : String) (l : RouteFilterList) (fs : Array Statement)
    (hfind : ctx.config.routeFilterLists.find? name = some l) (hp : l.permits ctx.original.network = true) :
    exec (f+5) (.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] fs) ctx s
      = .ok ({ret := true, value := false}, s) := by
  simp only [exec]
  rw [bind_run _ _ ctx s _ s (L4 (f+3) ctx s name l hfind hp)]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [bind_run _ _ ctx s _ s (L3 f ctx s)]
  rfl

theorem L6 (f : Nat) (ctx : Context) (s : State) (pol : RoutingPolicy) (st : Statement) (rest : List Statement)
    (hst : pol.statements.toList = st :: rest)
    (hex : exec (f+5) st ctx s = .ok ({ret := true, value := false}, s)) :
    callPolicy (f+6) pol ctx s = .ok ({value := false}, s) := by
  simp only [callPolicy]
  rw [← Array.forIn_toList, hst]
  simp only [List.forIn_cons, bind_assoc]
  rw [bind_run _ _ ctx s _ s hex]
  rfl

def retFalseB (ts : Array Statement) : Bool :=
  match ts.toList with
  | [.traceable inner] => match inner.toList with
    | [.static .returnFalse] => true
    | _ => false
  | _ => false

def firstDenies (c : Configuration) (pol : RoutingPolicy) (n : Prefix) : Bool :=
  match pol.statements.toList with
  | .ifThen (.matchPrefixSet (.named name)) ts _ :: _ =>
    (match c.routeFilterLists.find? name with
      | some l => l.permits n
      | none => false) && retFalseB ts
  | _ => false

theorem process_rejects {ctx : Context} {pol : RoutingPolicy} {n : Prefix}
    (hc : firstDenies ctx.config pol n = true) (hn : ctx.original.network = n)
    {out : Route} {o : Outcome} (h : process ctx pol out = .ok o) : o.accepted = false := by
  unfold firstDenies at hc
  split at hc
  case h_2 => cases hc
  case h_1 name ts fs rest hst =>
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hl, hts⟩ := hc
    split at hl
    case h_2 => cases hl
    case h_1 l hfind =>
      unfold retFalseB at hts
      split at hts
      case h_2 => cases hts
      case h_1 inner hts' =>
        split at hts
        case h_2 => cases hts
        case h_1 hinner =>
          have e1 : ts = #[.traceable inner] := by
            rw [← Array.toArray_toList (xs := ts), hts']
          have e2 : inner = #[.static .returnFalse] := by
            rw [← Array.toArray_toList (xs := inner), hinner]
          subst e1 e2
          subst hn
          have hc := L6 250 ctx { output := out } pol _ rest hst
            (L5 250 ctx _ name l fs hfind hl)
          have hp : process ctx pol out = .ok { accepted := false, output := out } := by
            unfold process
            rw [show policyFuel = 250 + 6 from rfl]
            simp only [ReaderT.run, StateT.run]
            rw [hc]; rfl
          rw [hp] at h
          cases h
          rfl

/-- An import over a session whose import policy denies `n` first gives no route for `n`. -/
theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy} {n : Prefix}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hc : firstDenies c pol n = true) {x z : Route} (hx : x.network = n)
    (h : Bgp.importRoute c s x = .ok (some z)) : False := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    by_cases hca : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hb, hca, pure, Except.pure] at h
    · cases hnh : x.nextHopIp? with
      | none => simp [hb, hca, hnh, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hb, hca, hnh, hpol, Bool.false_eq_true, ite_false, bind, Except.bind,
          Functor.map, Except.map] at h
        split at h
        · cases h
        · rename_i o ho
          have := process_rejects (ctx := Bgp.policyContext c s .in x) hc hx ho
          simp [this, pure, Except.pure] at h

end FatTreeProof
