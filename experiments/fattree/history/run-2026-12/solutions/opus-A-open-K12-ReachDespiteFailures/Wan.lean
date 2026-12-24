import LeanBatfishLib
namespace FatTree.Open.K12.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy
set_option linter.unusedSimpArgs false

theorem eval_mps (f : Nat) {ctx : Context} {s : State} {nm : String} {l : RouteFilterList}
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) :
    ((eval (f+1) (.matchPrefixSet (.named nm))).run ctx).run s = .ok ({ value := true }, s) := by
  simp only [eval]
  simp [hl, hp, readThe, MonadReaderOf.read, ReaderT.read, bind, ReaderT.bind, ReaderT.run, read, MonadReader.read, pure, ReaderT.pure, StateT.pure, StateT.run, StateT.bind, Except.pure, Except.bind]

theorem exec_ret (f : Nat) {ctx : Context} {s : State} :
    ((exec (f+3) (.traceable #[.static .returnFalse])).run ctx).run s =
      .ok ({ ret := true, value := false }, s) := by
  simp only [exec, execAll]
  simp [staticStatement, bind, ReaderT.bind, ReaderT.run, pure, ReaderT.pure, StateT.pure, StateT.run, StateT.bind, Except.pure, Except.bind, forIn, Array.forIn_toList]

theorem exec_first (f : Nat) {ctx : Context} {s : State} {nm : String} {l : RouteFilterList}
    {rest : Array Statement}
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) :
    ((exec (f+5) (.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] rest)).run ctx).run s =
      .ok ({ ret := true, value := false }, s) := by
  have h1 := eval_mps (f+3) (s := s) hl hp
  have h2 := exec_ret f (ctx := ctx) (s := s)
  simp only [ReaderT.run, StateT.run] at h1 h2
  rw [show f + 5 = (f + 4) + 1 from rfl, exec]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, ReaderT.run, StateT.run, h1]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [show f + 4 = (f + 3) + 1 from rfl, execAll]
  simp [h2, bind, ReaderT.bind, ReaderT.run, pure, ReaderT.pure, StateT.pure, StateT.run, StateT.bind, Except.pure, Except.bind, forIn, Array.forIn_toList]

theorem process_reject_first {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome}
    {nm : String} {rest : Array Statement} {l : RouteFilterList}
    (hs : pol.statements = #[.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] rest])
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true)
    (h : process ctx pol out = .ok o) : o.accepted = false := by
  have h1 := exec_first 250 (s := { output := out }) (rest := rest) hl hp
  simp only [ReaderT.run, StateT.run] at h1
  unfold process at h
  rw [show policyFuel = 255 + 1 from rfl] at h
  simp only [callPolicy, hs] at h
  simp [h1, bind, ReaderT.bind, ReaderT.run, pure, ReaderT.pure, StateT.pure, StateT.run, StateT.bind, Except.pure, Except.bind, forIn, Array.forIn_toList] at h
  rw [← h]

def isRetFalse (ts : Array Statement) : Bool :=
  match ts.toList with
  | [.traceable inner] => match inner.toList with
    | [.static .returnFalse] => true
    | _ => false
  | _ => false

theorem isRetFalse_eq {ts : Array Statement} (h : isRetFalse ts = true) :
    ts = #[.traceable #[.static .returnFalse]] := by
  unfold isRetFalse at h
  split at h
  · rename_i inner hts
    split at h
    · rename_i hin
      apply Array.toList_inj.mp
      rw [hts]
      simp only [List.cons.injEq, Statement.traceable.injEq, and_true]
      apply Array.toList_inj.mp
      rw [hin]
    · cases h
  · cases h

/-- The import policy `pol` denies, by its first clause, the networks `n` its prefix list
permits. -/
def deniesFirst (c : Configuration) (pol : RoutingPolicy) (n : Prefix) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.matchPrefixSet (.named nm)) ts _] =>
    isRetFalse ts && match c.routeFilterLists.find? nm with
      | some l => l.permits n
      | none => false
  | _ => false

theorem importRoute_reject {c : Configuration} {s : Bgp.Session} {x y : Route}
    {pol : RoutingPolicy} (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hd : deniesFirst c pol x.network = true) :
    Bgp.importRoute c s x ≠ .ok (some y) := by
  intro h
  unfold deniesFirst at hd
  split at hd
  · rename_i nm ts rest hst
    simp only [Bool.and_eq_true] at hd
    obtain ⟨hts, hl⟩ := hd
    have hts := isRetFalse_eq hts
    subst hts
    have hs : pol.statements = #[.ifThen (.matchPrefixSet (.named nm))
        #[.traceable #[.static .returnFalse]] rest] := by
      apply Array.toList_inj.mp; rw [hst]
    split at hl
    · rename_i l hl'
      unfold Bgp.importRoute at h
      cases hb : x.bgp with
      | none => simp [hb, pure, Except.pure, bind, Except.bind] at h
      | some attrs =>
        cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs
        · cases hn : x.nextHopIp? with
          | none => simp [hb, hc, hn, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          | some nh =>
            simp only [hb, hc, hn, hpol, pure, Except.pure, bind, Except.bind] at h
            simp only [Bool.false_eq_true, ite_false] at h
            split at h
            · cases h
            · rename_i o ho
              have := process_reject_first (ctx := Bgp.policyContext c s .in x) hs hl' hl ho
              simp [this] at h
        · simp [hb, hc, pure, Except.pure, bind, Except.bind] at h
    · cases hl
  · cases hd

end FatTree.Open.K12.Sol
