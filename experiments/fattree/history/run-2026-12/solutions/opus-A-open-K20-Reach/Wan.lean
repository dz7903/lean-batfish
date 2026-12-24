import LeanBatfish
set_option linter.unusedSimpArgs false

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem exec_reject (ctx : Policy.Context) (s : Policy.State)
    (rest : Array Statement) (L : RouteFilterList)
    (hL : ctx.config.routeFilterLists.find? "INTERNAL" = some L)
    (hperm : L.permits ctx.original.network = true) :
    Policy.exec 255 (.ifThen (.matchPrefixSet (.named "INTERNAL"))
      #[.traceable #[.static .returnFalse]] rest) ctx s = .ok ({ ret := true, value := false }, s) := by
  rw [show (255 : Nat) = 254 + 1 from rfl, Policy.exec]
  rw [show (254 : Nat) = 253 + 1 from rfl, Policy.eval]
  have h2 : ∀ s', Policy.exec 253 (.traceable #[.static .returnFalse]) ctx s' = Except.ok ({ ret := true, value := false }, s') := fun s' => rfl
  have hr : (readThe Context : Policy.PolicyM Context) ctx s = Except.ok (ctx, s) := rfl
  simp only [bind, ReaderT.bind, read, MonadReader.read, StateT.bind, Except.bind, hr, hL, hperm, ite_true]
  simp only [Policy.execAll.eq_2, Policy.exec.eq_2, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil, List.toList_toArray, ReaderT.pure, StateT.pure, pure, Except.pure, Policy.staticStatement, bind, ReaderT.bind, StateT.bind, Except.bind]
  simp [ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, Except.bind, Except.pure, Policy.execAll.eq_2, Policy.exec.eq_2, Policy.staticStatement, ← Array.forIn_toList, h2]
  rfl

end FatTree.Open.K20.Trial

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem process_reject (ctx : Policy.Context) (P : RoutingPolicy) (out : Route)
    (rest : Array Statement) (L : RouteFilterList)
    (hP : P.statements = #[.ifThen (.matchPrefixSet (.named "INTERNAL"))
      #[.traceable #[.static .returnFalse]] rest])
    (hL : ctx.config.routeFilterLists.find? "INTERNAL" = some L)
    (hperm : L.permits ctx.original.network = true) :
    ∃ o, Policy.process ctx P out = .ok o ∧ o.accepted = false := by
  have he := exec_reject ctx { output := out } rest L hL hperm
  unfold Policy.process
  rw [show policyFuel = 255 + 1 from rfl, Policy.callPolicy, hP]
  simp [ReaderT.run, StateT.run, ReaderT.bind, ReaderT.pure, StateT.bind, StateT.pure, Except.bind,
    Except.pure, ← Array.forIn_toList, bind, pure, he]

theorem import_reject (c : Configuration) (s : Bgp.Session) (x : Route) (P : RoutingPolicy)
    (rest : Array Statement) (L : RouteFilterList)
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hP : P.statements = #[.ifThen (.matchPrefixSet (.named "INTERNAL"))
      #[.traceable #[.static .returnFalse]] rest])
    (hL : c.routeFilterLists.find? "INTERNAL" = some L)
    (hperm : L.permits x.network = true) (y : Route) :
    Bgp.importRoute c s x ≠ .ok (some y) := by
  intro h
  have key : ∀ out, ∃ o, Policy.process (Bgp.policyContext c s .in x) P out = .ok o ∧
      o.accepted = false := fun out => process_reject _ P out rest L hP hL hperm
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc] at h
      cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
      | some nh =>
        simp only [hn, hpol, Bool.false_eq_true, ↓reduceIte] at h
        simp only [bind, Except.bind] at h
        split at h
        · cases h
        · rename_i o' ho'
          obtain ⟨o, ho, hacc⟩ := key _
          rw [ho] at ho'
          cases ho'
          simp [hacc, pure, Except.pure] at h

end FatTree.Open.K20.Trial
