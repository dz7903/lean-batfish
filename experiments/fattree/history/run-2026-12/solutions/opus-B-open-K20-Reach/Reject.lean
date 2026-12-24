import LeanBatfishLib

/-!
# Import policies that reject a prefix outright

A policy whose first statement is `if <network in route-filter list L> then return false`
rejects every route whose network `L` permits, whatever its other attributes. The cores'
`FROM-WAN` import policy starts so (`deny 10 match ip address prefix-list INTERNAL`), so
nothing the WAN announces for a fabric prefix is ever imported.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

set_option linter.unusedSimpArgs false

/-- The first statement of `P` returns false for routes whose network a route-filter list of
`c` permits, and that list permits `n`. -/
def rejectFirstB (c : Configuration) (P : RoutingPolicy) (n : Prefix) : Bool :=
  match P.statements.toList with
  | .ifThen (.matchPrefixSet (.named L)) ts _ :: _ =>
    (match ts.toList with
     | [.traceable inner] => (match inner.toList with | [.static .returnFalse] => true | _ => false)
     | _ => false) &&
    (match c.routeFilterLists.find? L with | some l => l.permits n | none => false)
  | _ => false

theorem exec_reject {ctx : Context} {s : State} {L : String} {fs : Array Statement}
    {l : RouteFilterList} (hl : ctx.config.routeFilterLists.find? L = some l)
    (h2 : l.permits ctx.original.network = true) (f : Nat) :
    ((exec (f + 5) (.ifThen (.matchPrefixSet (.named L)) #[.traceable #[.static .returnFalse]] fs)).run
      ctx).run s = .ok ({ ret := true, value := false }, s) := by
  rw [exec]
  simp only [bind, ReaderT.bind, StateT.bind, ReaderT.run, StateT.run]
  rw [eval]
  simp [ReaderT.read, read, MonadReader.read, MonadReaderOf.read, hl, h2, StateT.bind, pure,
    ReaderT.pure, StateT.pure, Except.pure, bind, Except.bind]
  simp only [readThe, MonadReaderOf.read, ReaderT.read, ReaderT.bind, ReaderT.pure, StateT.pure,
    StateT.bind, pure, Except.pure, bind, Except.bind, hl, h2]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [execAll]
  simp only [ReaderT.bind, ReaderT.pure, StateT.pure, StateT.bind, pure, Except.pure, bind,
    Except.bind]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, Array.toList]
  rw [exec]
  simp only [ReaderT.bind, ReaderT.pure, StateT.pure, StateT.bind, pure, Except.pure, bind,
    Except.bind]
  rw [execAll]
  simp only [ReaderT.bind, ReaderT.pure, StateT.pure, StateT.bind, pure, Except.pure, bind,
    Except.bind]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, Array.toList]
  rw [exec]
  simp [staticStatement, ReaderT.bind, ReaderT.pure, StateT.pure, StateT.bind, pure, Except.pure,
    bind, Except.bind]

theorem callPolicy_reject {ctx : Context} {P : RoutingPolicy} {s : State} {res : Result × State}
    (hP : rejectFirstB ctx.config P ctx.original.network = true)
    (h : ((callPolicy policyFuel P).run ctx).run s = .ok res) : res.1.value = false := by
  unfold rejectFirstB at hP
  split at hP
  · rename_i L ts fs rest hst
    simp only [Bool.and_eq_true] at hP
    obtain ⟨h1, h2⟩ := hP
    split at h1 <;> try contradiction
    rename_i inner hts
    split at h1 <;> try contradiction
    rename_i hinner
    split at h2 <;> try contradiction
    rename_i l hl
    have hts' : ts = #[.traceable inner] := by rw [← Array.toArray_toList (xs := ts), hts]
    have hin' : inner = #[.static .returnFalse] := by
      rw [← Array.toArray_toList (xs := inner), hinner]
    subst hts' hin'
    rw [show policyFuel = 255 + 1 from rfl] at h
    simp only [callPolicy] at h
    rw [← Array.forIn_toList, hst] at h
    simp only [List.forIn_cons] at h
    simp only [bind, ReaderT.bind, StateT.bind, ReaderT.run, StateT.run] at h
    have he := exec_reject (s := s) (fs := fs) hl h2 250
    simp only [ReaderT.run, StateT.run] at he
    rw [show (255 : Nat) = 250 + 5 from rfl, he] at h
    simp [ReaderT.pure, StateT.pure, pure, Except.pure, bind, Except.bind] at h
    subst h; rfl
  · contradiction

theorem process_reject {ctx : Context} {P : RoutingPolicy} {out : Route} {o : Outcome}
    (hP : rejectFirstB ctx.config P ctx.original.network = true)
    (h : process ctx P out = .ok o) : o.accepted = false := by
  unfold process at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have := callPolicy_reject hP hres
    simp [this]

/-- An import whose policy rejects the route's network imports nothing. -/
theorem importRoute_reject {c : Configuration} {s : Bgp.Session} {r : Route} {P : RoutingPolicy}
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hrej : rejectFirstB c P r.network = true) (y : Route) :
    Bgp.importRoute c s r ≠ .ok (some y) := by
  intro h
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hP] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try contradiction)
  rename_i v ho hacc
  have := process_reject (ctx := Bgp.policyContext c s .in r) hrej ho
  rw [this] at hacc
  cases hacc

end FatTreeTrial
