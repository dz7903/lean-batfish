import LeanBatfishLib

/-!
# A policy that first refuses a prefix list

A routing policy whose first statement is `if <network in prefix list> then return false`
refuses every route whose network the list permits, whatever its other attributes. The import
policy from the WAN at the cores (`FROM-WAN`) starts so, with the fabric's prefixes.
-/

namespace FatTree.Open.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The statements are `[return false]`. -/
def isRetFalse (ts : Array Statement) : Bool :=
  match ts.toList with
  | [.traceable inner] => match inner.toList with
    | [.static .returnFalse] => true
    | _ => false
  | _ => false

/-- The policy starts by refusing the routes whose network the prefix list `n` permits; the
list is defined in `c` and permits `dst`. -/
def rejectShape (c : Configuration) (dst : Prefix) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | (.ifThen (.matchPrefixSet (.named n)) ts _) :: _ =>
    isRetFalse ts && match c.routeFilterLists.find? n with
      | some l => l.permits dst
      | none => false
  | _ => false

theorem eval_mps (f : Nat) (n : String) (ctx : Context) (s : State) (l : RouteFilterList)
    (hfind : ctx.config.routeFilterLists.find? n = some l) (hl : l.permits ctx.original.network = true) :
    eval (f+1) (.matchPrefixSet (.named n)) ctx s = .ok ({value := true}, s) := by
  simp only [eval]
  simp [hfind, hl, bind, StateT.bind, ReaderT.bind, Except.bind, read, MonadReader.read,
    ReaderT.read, MonadReaderOf.read, readThe, StateT.pure, Except.pure, pure, ReaderT.pure]

theorem execAll_rf (f : Nat) (ctx : Context) (s : State) :
    execAll (f+1+1+1+1) #[.traceable #[.static .returnFalse]] ctx s = .ok (some {ret := true, value := false}, s) := by
  simp [execAll, exec, staticStatement, forIn, bind, pure, StateT.bind, StateT.pure, ReaderT.bind, ReaderT.pure, Except.bind, Except.pure]

theorem exec_if (f : Nat) (n : String) (fs : Array Statement) (ctx : Context) (s : State) (l : RouteFilterList)
    (hfind : ctx.config.routeFilterLists.find? n = some l) (hl : l.permits ctx.original.network = true) :
    exec (f+1+1+1+1+1) (.ifThen (.matchPrefixSet (.named n)) #[.traceable #[.static .returnFalse]] fs) ctx s
      = .ok ({ret := true, value := false}, s) := by
  have h1 := eval_mps (f+1+1+1) n ctx s l hfind hl
  have h2 : execAll (f+4) #[.traceable #[.static .returnFalse]] ctx s = .ok (some {ret := true, value := false}, s) := execAll_rf f ctx s
  simp only [exec]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, h1]
  unfold ReaderT.bind
  simp only [bind, StateT.bind]
  simp only [Bool.false_eq_true, if_false, ite_true]
  simp only [StateT.bind, h2]
  rfl

theorem callPolicy_rej (f : Nat) (n : String) (fs : Array Statement) (rest : List Statement)
    (pol : RoutingPolicy) (ctx : Context) (s : State) (l : RouteFilterList)
    (hst : pol.statements.toList = .ifThen (.matchPrefixSet (.named n)) #[.traceable #[.static .returnFalse]] fs :: rest)
    (hfind : ctx.config.routeFilterLists.find? n = some l) (hl : l.permits ctx.original.network = true) :
    callPolicy (f+1+1+1+1+1+1) pol ctx s = .ok ({value := false}, s) := by
  have h := exec_if f n fs ctx s l hfind hl
  simp only [callPolicy]
  rw [← Array.forIn_toList, hst]
  simp only [List.forIn_cons]
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, h]
  simp [pure, ReaderT.pure, StateT.pure, Except.pure]

theorem process_rejects {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome}
    (hs : rejectShape ctx.config ctx.original.network pol = true)
    (h : process ctx pol out = .ok o) : o.accepted = false := by
  unfold rejectShape at hs
  split at hs
  · rename_i n ts fs rest hst
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hts, hl⟩ := hs
    unfold isRetFalse at hts
    split at hts
    · rename_i inner hts'
      split at hts
      · rename_i hin
        have hts : ts = #[.traceable #[.static .returnFalse]] := by
          cases ts; cases inner; simp_all
        subst hts
        split at hl
        · rename_i l hfind
          have hc := callPolicy_rej 250 n fs rest pol ctx { output := out } l hst hfind hl
          simp only [process, policyFuel] at h
          rw [show (256 : Nat) = 250 + 1 + 1 + 1 + 1 + 1 + 1 from rfl] at h
          simp only [bind, StateT.run, ReaderT.run, Except.bind, hc, pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          rfl
        · cases hl
      · cases hts
    · cases hts
  · cases hs

/-- The import over session `s` refuses every route for `dst` when its policy starts by
refusing a prefix list that permits `dst`. -/
def importRejectsB (c : Configuration) (s : Bgp.Session) (dst : Prefix) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some pol => rejectShape c dst pol
  | none => false

theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {dst : Prefix} {x y : Route}
    (hc : importRejectsB c s dst = true) (hx : x.network = dst) :
    Bgp.importRoute c s x ≠ .ok (some y) := by
  intro h
  unfold importRejectsB at hc
  split at hc
  · rename_i pol hpol
    unfold Bgp.importRoute at h
    simp only [hpol, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals (try simp_all; done)
    rename_i hproc hacc
    have := process_rejects (ctx := Bgp.policyContext c s .in x)
      (by simpa [Bgp.policyContext, hx] using hc) hproc
    rw [this] at hacc; cases hacc
  · cases hc

end FatTree.Open.K12.VF
