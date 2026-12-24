import LeanBatfishLib
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

namespace FatTree.Open.K12

def rejectsFirst (c : Configuration) (P : RoutingPolicy) (n : Prefix) : Bool :=
  match P.statements.toList with
  | .ifThen (.matchPrefixSet (.named nm)) ts _ :: _ =>
    (match ts.toList with
     | [.traceable inner] => (match inner.toList with | [.static .returnFalse] => true | _ => false)
     | _ => false) &&
    (match c.routeFilterLists.find? nm with | some l => l.permits n | none => false)
  | _ => false

theorem process_rejects {ctx : Context} {P : RoutingPolicy} (out : Route)
    (h : rejectsFirst ctx.config P ctx.original.network = true) :
    process ctx P out = .ok { accepted := false, output := out } := by
  unfold rejectsFirst at h
  split at h
  next nm ts fs rest hst =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    next inner hts =>
      split at h1
      next hinner =>
        split at h2
        next l hl =>
          unfold process
          rw [show policyFuel = 254 + 1 + 1 from rfl]
          simp only [callPolicy, ← Array.forIn_toList, hst, List.forIn_cons]
          rw [exec, eval]
          simp only [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, read, ReaderT.read, MonadReader.read, MonadReaderOf.read, readThe, monadLift, MonadLift.monadLift, StateT.lift, hl, h2]
          simp only [Bool.false_eq_true, ite_false, ite_true]
          rw [execAll.eq_def]
          simp only [← Array.forIn_toList, hts, List.forIn_cons, List.forIn_nil]
          rw [exec.eq_def]
          simp only []
          rw [execAll.eq_def]
          simp only [← Array.forIn_toList, hinner, List.forIn_cons, List.forIn_nil]
          rw [exec.eq_def]
          simp only [staticStatement, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
          simp [ReaderT.pure, StateT.pure, pure, Except.pure]
        all_goals simp at h2
      all_goals simp at h1
    all_goals simp at h1
  all_goals simp at h

theorem importRoute_none {c : Configuration} {s : Bgp.Session} {x : Route} {P : RoutingPolicy}
    (hP : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hrej : rejectsFirst c P x.network = true) (hnh : x.nextHopIp?.isSome = true) :
    Bgp.importRoute c s x = .ok none := by
  obtain ⟨nh, hnh⟩ := Option.isSome_iff_exists.mp hnh
  unfold Bgp.importRoute
  cases hb : x.bgp with
  | none => simp [pure, Except.pure]
  | some attrs =>
    simp only [hnh, hP, bind, Except.bind, pure, Except.pure]
    split
    · rfl
    · rw [process_rejects _ (by simpa [Bgp.policyContext] using hrej)]
      simp
