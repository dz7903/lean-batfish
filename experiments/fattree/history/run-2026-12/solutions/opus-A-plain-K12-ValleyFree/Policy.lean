import LeanBatfishLib

/-! Generic facts about the policies and route transformations of the `plain` fat tree. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- A policy that calls a policy which returns true, accepting what it returns true for: the
peer export policy Batfish builds for a Cisco neighbor without route map. -/
def isAcceptAll (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call cname) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] =>
      match c.routingPolicies.find? cname with
      | some com =>
        match com.statements.toList with
        | [.static .returnTrue] => true
        | _ => false
      | none => false
    | _, _ => false
  | _ => false

macro "msimp" : tactic => `(tactic| simp only [StateT.run, ReaderT.run, bind, StateT.bind,
  ReaderT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, ReaderT.pure,
  Except.pure, read, readThe, MonadReaderOf.read, ReaderT.read, modify, modifyGet,
  MonadStateOf.modifyGet, StateT.modifyGet, MonadState.get, MonadState.modifyGet,
  MonadReader.read, Except.bind, List.forIn_toArray, List.forIn_cons, List.forIn_nil, liftM,
  monadLift, MonadLift.monadLift, StateT.lift, Bool.false_eq_true, Bool.or_false, Bool.true_or,
  ite_true, ite_false, reduceIte])

theorem process_acceptAll_aux (ctx : Context) (pol common : RoutingPolicy) (r : Route)
    (cname : String)
    (hp : pol.statements = #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]])
    (hc : ctx.config.routingPolicies.find? cname = some common)
    (hcs : common.statements = #[.static .returnTrue]) :
    Policy.process ctx pol r = .ok ⟨true, r⟩ := by
  unfold Policy.process
  rw [show policyFuel = 252 + 1 + 1 + 1 + 1 from rfl]
  rw [callPolicy, hp]
  msimp
  rw [exec.eq_def]; msimp
  rw [eval.eq_def]; msimp; simp only [lookupPolicy]; msimp; simp only [hc]
  rw [callPolicy.eq_def]; msimp; simp only [hcs]; msimp
  rw [exec.eq_def]; msimp; simp only [staticStatement]; msimp
  rw [execAll.eq_def]; msimp
  rw [exec.eq_def]; msimp; simp only [staticStatement]; msimp
  simp

theorem process_acceptAll {ctx : Context} {pol : RoutingPolicy} (r : Route)
    (h : isAcceptAll ctx.config pol = true) : Policy.process ctx pol r = .ok ⟨true, r⟩ := by
  unfold isAcceptAll at h
  split at h
  next cname ts fs hst =>
    split at h
    next hts hfs =>
      split at h
      next com hc =>
        split at h
        next hcs =>
          apply process_acceptAll_aux ctx pol com r cname _ hc
          · obtain ⟨_, ⟨l⟩⟩ := com; simp_all
          · obtain ⟨_, ⟨l⟩⟩ := pol; obtain ⟨_⟩ := ts; obtain ⟨_⟩ := fs; simp_all
        all_goals simp at h
      all_goals simp at h
    all_goals simp at h
  all_goals simp at h

/-! ## Export and import over an eBGP session without policies -/

/-- The facts about a session (seen from the sender) that make export plain. -/
structure PlainExport (c : Configuration) (s : Bgp.Session) : Prop where
  pol : ∃ pol, c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    isAcceptAll c pol = true
  ebgp : s.isEbgp = true
  sc : s.localEnd.af.capabilities.sendCommunity = false
  se : s.localEnd.af.capabilities.sendExtendedCommunity = false
  mode : s.localEnd.af.capabilities.allowRemoteAsOut = .always

theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} (h : PlainExport c s) (r : Route) :
    Bgp.exportRoute c s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  obtain ⟨pol, hpol, hacc⟩ := h.pol
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => simp [pure, Except.pure]
  | some pre =>
    simp only [hpol, bind, Except.bind]
    rw [process_acceptAll pre (ctx := Bgp.policyContext c s .out r) hacc]
    simp [pure, Except.pure]

/-- What a learned route looks like. -/
structure Learned (s ls : Bgp.Session) (r y : Route) : Prop where
  network : y.network = r.network
  protocol : y.protocol = .bgp
  nonRouting : y.nonRouting = false
  generated : y.generated = r.generated
  nextHop : y.nextHop = .ip s.localIp
  attrs : ∃ ya, y.bgp = some ya ∧ ya.asPath = #[AsSet.single s.localAs] ++ r.asPath ∧
    ya.weight = 0 ∧ ya.localPreference = 100 ∧ ya.communities = {} ∧
    ya.receivedFrom = .ip ls.remoteIp ∧ ya.originMechanism = .learned
  noLoop : Bgp.AsPath.containsAs (#[AsSet.single s.localAs] ++ r.asPath) ls.localAs = false

theorem learned_form {c c' : Configuration} {s ls : Bgp.Session} (h : PlainExport c s)
    (hls : ls.isEbgp = true) (himpPol : ls.localEnd.af.importPolicy = none) {r x y : Route}
    (hx : Bgp.exportRoute c s r = .ok (some x)) (hy : Bgp.importRoute c' ls x = .ok (some y)) :
    Learned s ls r y := by
  rw [exportRoute_eq h] at hx
  simp only [Except.ok.injEq, Option.map_eq_some_iff] at hx
  obtain ⟨pre, hpre, rfl⟩ := hx
  unfold Bgp.preExport at hpre
  simp only [h.ebgp, h.mode] at hpre
  cases ha : r.bgp with
  | none => simp [ha] at hpre
  | some a =>
    simp only [ha] at hpre
    simp [bind, Option.bind, guard, failure, pure, h.ebgp, Bgp.preExport.reflectedClusterList] at hpre
    repeat' split at hpre
    all_goals (try (simp at hpre; done))
    all_goals
      dsimp only at hpre
      simp only [Option.some.injEq] at hpre
      subst hpre
      unfold Bgp.importRoute at hy
      simp only [Bgp.postExport, Route.nextHopIp?, hls, h.ebgp, h.sc, h.se, himpPol] at hy
      simp only [ite_true, Option.getD_some, Bool.not_false, Bool.not_true, Bool.false_eq_true] at hy
      split at hy
      · simp [pure, Except.pure] at hy
      · rename_i hloop
        simp only [pure, Except.pure, Option.bind_none, Except.ok.injEq, Option.some.injEq] at hy
        subst hy
        refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
        · refine ⟨_, rfl, ?_⟩
          simp [Route.asPath, ha, Bgp.dropNonTransitive, CommunitySet.filter, BgpAttrs.defaultLocalPreference]
        · simpa [Route.asPath, ha] using hloop

theorem learned_exists {c c' : Configuration} {s ls : Bgp.Session} (h : PlainExport c s)
    (hls : ls.isEbgp = true) (himpPol : ls.localEnd.af.importPolicy = none) {r : Route}
    {a : BgpAttrs} (ha : r.bgp = some a) (hc : a.communities = {})
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s.localAs] ++ a.asPath) ls.localAs = false) :
    ∃ x, Bgp.exportRoute c s r = .ok (some x) ∧ ∃ y, Bgp.importRoute c' ls x = .ok (some y) := by
  rw [exportRoute_eq h]
  unfold Bgp.preExport
  simp only [h.ebgp, h.mode, ha, hc]
  simp [bind, Option.bind, guard, failure, pure, Bgp.preExport.reflectedClusterList,
    CommunitySet.contains, Bgp.allowAsPathOut, hc]
  unfold Bgp.importRoute
  simp only [Bgp.postExport, Route.nextHopIp?, hls, h.ebgp, h.sc, h.se, himpPol]
  simp only [ite_true, Option.getD_some, Bool.not_false, Bool.not_true, Bool.false_eq_true, hloop]
  simp [pure, Except.pure, hloop]

end FatTree.Plain.K12.Trial
