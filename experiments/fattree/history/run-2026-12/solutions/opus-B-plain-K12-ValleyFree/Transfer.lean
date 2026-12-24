import LeanBatfishLib

/-!
# How a route crosses one eBGP session of the `plain` fat tree

The sessions of the `plain` fat tree carry no route map: the export policy Batfish generates
calls a common policy that returns true, there is no import policy, and communities are not
sent. Over such a session a BGP route keeps its network and gets the sender's AS prepended.
-/

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The shape of the generated export policies: call `name`, accept if it returns true. -/
def acceptAllCall? (P : RoutingPolicy) : Option String :=
  match P.statements.toList with
  | [.ifThen (.call n) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => some n
    | _, _ => none
  | _ => none

/-- The shape of the common export policy: return true. -/
def isReturnTrue (C : RoutingPolicy) : Bool :=
  match C.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

theorem acceptAllCall?_spec {P : RoutingPolicy} {n : String} (h : acceptAllCall? P = some n) :
    P.statements = #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]] := by
  unfold acceptAllCall? at h
  rcases P with ⟨_, ⟨l⟩⟩
  simp only at h ⊢
  split at h
  next _ n' ts fs =>
    split at h
    next _ _ hts hfs =>
      cases h
      rcases ts with ⟨ts⟩
      rcases fs with ⟨fs⟩
      simp only at hts hfs
      subst hts hfs
      rfl
    next => cases h
  next => cases h

theorem isReturnTrue_spec {C : RoutingPolicy} (h : isReturnTrue C = true) :
    C.statements = #[.static .returnTrue] := by
  unfold isReturnTrue at h
  rcases C with ⟨_, ⟨l⟩⟩
  simp only at h ⊢
  split at h
  next => rfl
  next => cases h

theorem callPolicy_acceptAll (ctx : Context) (P C : RoutingPolicy) (name : String)
    (hP : P.statements = #[.ifThen (.call name) #[.static .exitAccept] #[.static .exitReject]])
    (hC : C.statements = #[.static .returnTrue])
    (hf : ctx.config.routingPolicies.find? name = some C) (f : Nat) (s : State) :
    ((callPolicy (f + 5) P).run ctx).run s = .ok ({ value := true, exit := true }, s) := by
  simp only [callPolicy, hP]
  simp only [exec, eval, lookupPolicy, callPolicy, execAll, staticStatement]
  simp [ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, read, get, modify, ReaderT.read, MonadState.get, StateT.get, getThe,
    MonadStateOf.get, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, readThe,
    MonadReaderOf.read, liftM, monadLift, MonadLift.monadLift, hf, hC]

/-- The generated export policy accepts every route and changes nothing. -/
theorem process_acceptAll {ctx : Context} {P C : RoutingPolicy} {name : String}
    (hP : acceptAllCall? P = some name) (hC : isReturnTrue C = true)
    (hf : ctx.config.routingPolicies.find? name = some C) (r : Route) :
    process ctx P r = .ok { accepted := true, output := r } := by
  rw [process, show policyFuel = 251 + 5 from rfl,
    callPolicy_acceptAll ctx P C name (acceptAllCall?_spec hP) (isReturnTrue_spec hC) hf]
  rfl

/-- What the checks ask of a session `s` (seen from the receiver) whose sender has
configuration `kc`. -/
structure PlainSession (kc : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  remoteAsOut : s.remoteEnd.af.capabilities.allowRemoteAsOut = .always
  noComm : s.remoteEnd.af.capabilities.sendCommunity = false
  noExtComm : s.remoteEnd.af.capabilities.sendExtendedCommunity = false
  noImport : s.localEnd.af.importPolicy = none
  exp : ∃ P C name, kc.routingPolicies.find? s.remoteEnd.af.exportPolicy = some P ∧
    acceptAllCall? P = some name ∧ isReturnTrue C = true ∧ kc.routingPolicies.find? name = some C

/-- A route as it is learned over a plain session. -/
structure Learned (s : Bgp.Session) (y : Route) : Prop where
  bgp : ∃ b, y.bgp = some b ∧ b.weight = 0 ∧ b.localPreference = 100 ∧ b.communities = {} ∧
    b.originMechanism = .learned ∧ b.receivedFrom = .ip s.remoteIp
  protocol : y.protocol = .bgp
  nextHop : y.nextHop = .ip s.remoteIp

theorem export_import {kc c : Configuration} {s : Bgp.Session} (hs : PlainSession kc s)
    {r x y : Route} (hx : Bgp.exportRoute kc s.reverse r = .ok (some x))
    (hy : Bgp.importRoute c s x = .ok (some y)) :
    y.network = r.network ∧ y.asPath = #[AsSet.single s.remoteAs] ++ r.asPath ∧
      y.generated = r.generated ∧ Learned s y := by
  obtain ⟨P, C, name, hP, hn, hC, hf⟩ := hs.exp
  unfold Bgp.exportRoute at hx
  cases hpre : Bgp.preExport s.reverse r with
  | none => simp [hpre, pure, Except.pure] at hx
  | some pre =>
    have hP' : kc.routingPolicies.find? s.reverse.localEnd.af.exportPolicy = some P := hP
    simp only [hpre, hP', bind, Except.bind] at hx
    rw [process_acceptAll hn hC hf] at hx
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Option.some.injEq] at hx
    subst hx
    unfold Bgp.preExport at hpre
    cases hb : r.bgp with
    | none => simp [hb] at hpre
    | some a =>
      simp [hb, Bgp.Session.reverse, hs.ebgp, hs.remoteAsOut, guard, failure, pure, bind, Option.bind, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList] at hpre
      split at hpre <;> try contradiction
      split at hpre <;> try contradiction
      simp only [Option.some.injEq] at hpre
      subst hpre
      unfold Bgp.importRoute at hy
      simp [Bgp.postExport, Bgp.Session.reverse, hs.ebgp, hs.noComm, hs.noExtComm, hs.noImport, Route.nextHopIp?, pure, Except.pure] at hy
      split at hy
      · cases hy
      · simp only [Except.ok.injEq, Option.some.injEq] at hy
        subst hy
        refine ⟨rfl, by simp [Route.asPath, hb], rfl, ⟨?_, rfl, rfl⟩⟩
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem export_import_some {kc c : Configuration} {s : Bgp.Session} (hs : PlainSession kc s)
    {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (hcomm : a.communities = {})
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ a.asPath) s.localAs = false) :
    ∃ x y, Bgp.exportRoute kc s.reverse r = .ok (some x) ∧
      Bgp.importRoute c s x = .ok (some y) := by
  obtain ⟨P, C, name, hP, hn, hC, hf⟩ := hs.exp
  have hP' : kc.routingPolicies.find? s.reverse.localEnd.af.exportPolicy = some P := hP
  unfold Bgp.exportRoute
  simp only [hP', bind, Except.bind]
  unfold Bgp.preExport
  simp [hb, hcomm, Bgp.Session.reverse, hs.ebgp, hs.remoteAsOut, guard, failure, pure, bind,
    Option.bind, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, CommunitySet.contains]
  rw [process_acceptAll hn hC hf]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  unfold Bgp.importRoute
  simp [Bgp.postExport, Bgp.Session.reverse, hs.ebgp, hs.noComm, hs.noExtComm, hs.noImport,
    Route.nextHopIp?, pure, Except.pure, hloop]

end FatTree.Plain.Trial
