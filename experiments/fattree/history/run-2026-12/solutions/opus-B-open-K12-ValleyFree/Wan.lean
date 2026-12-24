import LeanBatfishLib

/-!
# What the cores import from the WAN

A policy whose first statement rejects the routes of a prefix list (`if match prefix-list then
return false`) accepts no route whose network the list permits. The cores' `FROM-WAN` starts with
`deny INTERNAL`, which permits the destination.
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model Policy

/-- The policy starts by rejecting the networks of a prefix list that permits `n`. -/
def rejectsFirstB (c : Configuration) (pol : RoutingPolicy) (n : Prefix) : Bool :=
  match pol.statements.toList with
  | .ifThen (.matchPrefixSet (.named nm)) ts _ :: _ =>
    (match ts.toList with
      | [.traceable inner] => (match inner.toList with
        | [.static .returnFalse] => true
        | _ => false)
      | _ => false) &&
    (match c.routeFilterLists.find? nm with
      | some l => l.permits n
      | none => false)
  | _ => false

set_option maxRecDepth 4000 in
theorem exec_first (ctx : Context) (s : State) (nm : String) (fs : Array Statement)
    (l : RouteFilterList) (hl' : ctx.config.routeFilterLists.find? nm = some l)
    (hl : l.permits ctx.original.network = true) :
    exec 255 (.ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs) ctx s =
      .ok ({ ret := true, value := false }, s) := by
  unfold exec
  simp only []
  unfold eval
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind, read, MonadReader.read, readThe,
    MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hl', hl]
  simp only [StateT.lift, Except.bind, Except.pure, Bool.false_eq_true, ↓reduceIte, bind, pure]
  unfold execAll
  simp only [ForIn.forIn, forIn]
  unfold exec
  unfold execAll
  unfold exec
  simp [staticStatement, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure]

set_option maxRecDepth 4000 in
theorem process_rejects {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome}
    (hs : rejectsFirstB ctx.config pol ctx.original.network = true)
    (h : process ctx pol out = .ok o) : o.accepted = false := by
  unfold rejectsFirstB at hs
  split at hs
  · rename_i nm ts fs rest hst
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hts, hl⟩ := hs
    split at hts
    · rename_i inner hts'
      split at hts
      · rename_i hinner
        split at hl
        · rename_i l hl'
          have ht : ts = #[.traceable inner] := by apply Array.toList_inj.mp; simp [hts']
          have hi : inner = #[.static .returnFalse] := by apply Array.toList_inj.mp; simp [hinner]
          subst ht hi
          have hp : pol.statements = (Statement.ifThen (.matchPrefixSet (.named nm))
              #[.traceable #[.static .returnFalse]] fs :: rest).toArray := by
            apply Array.toList_inj.mp; simp [hst]
          unfold process at h
          simp only [policyFuel] at h
          rw [show (256:Nat) = 255 + 1 from rfl] at h
          unfold callPolicy at h
          simp only [hp, List.forIn_toArray, List.forIn_cons] at h
          simp [bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
            Except.pure, ReaderT.run, StateT.run, exec_first ctx _ nm fs l hl' hl] at h
          rw [← h]
        · cases hl
      · cases hts
    · cases hts
  · cases hs

/-- A route imported over a session whose import policy rejects first the networks of a prefix
list that permits the route's network: none. -/
theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hs : (match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
      | some pol => rejectsFirstB c pol x.network
      | none => false) = true)
    (h : Bgp.importRoute c s x = .ok (some y)) : False := by
  cases hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | none => rw [hpol] at hs; cases hs
  | some pol =>
    rw [hpol] at hs
    unfold Bgp.importRoute at h
    rw [hpol] at h
    simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    repeat' split at h
    all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
    all_goals (try (cases h; done))
    all_goals
      rename_i _ o ho hacc
      have := process_rejects (ctx := Bgp.policyContext c s .in x) hs ho
      simp_all

end FatTree.Open.K12.Trial
