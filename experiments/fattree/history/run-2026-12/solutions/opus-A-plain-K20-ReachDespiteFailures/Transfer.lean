import experiments.fattree.runs.trial.Checks

/-! How a dst route moves over a session of the plain fat tree. -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem process_id (ctx : Context) (pol cp : RoutingPolicy) (out : Route)
    (hpol : pol.statements = #[Statement.ifThen (BooleanExpr.call commonName)
      #[.static .exitAccept] #[.static .exitReject]])
    (hc : ctx.config.routingPolicies.find? commonName = some cp)
    (hcp : cp.statements = #[.static .returnTrue]) :
    Policy.process ctx pol out = .ok { accepted := true, output := out } := by
  unfold Policy.process
  simp only [policyFuel]
  rw [callPolicy.eq_2, hpol]
  simp only [List.forIn_cons, Array.forIn_toList.symm, List.forIn_nil]
  rw [exec.eq_def]
  simp only [Nat.succ_eq_add_one]
  rw [eval.eq_def]
  simp only [lookupPolicy, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hc, ReaderT.run, StateT.run, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift, MonadLift.monadLift, StateT.lift, ReaderT.instMonadLift, StateT.instMonadLift]
  rw [callPolicy.eq_def]
  simp only [hcp, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ReaderT.pure, StateT.pure, Except.pure, pure, ReaderT.bind, StateT.bind, bind, Except.bind]
  simp only [List.forIn_cons, List.forIn_nil, ← Array.forIn_toList, List.toList_toArray]
  rw [exec.eq_def]
  simp only [staticStatement, monadLift, MonadLift.monadLift, ReaderT.instMonadLift, StateT.lift, StateT.modifyGet, ReaderT.pure, StateT.pure, Except.pure, pure, ReaderT.bind, StateT.bind, bind, Except.bind, get, getThe, MonadStateOf.get, StateT.get, liftM, ite_true, ite_false, Bool.true_eq_false]
  simp only [Bool.false_eq_true, ite_false, ite_true, ReaderT.pure, StateT.pure, Except.pure, pure]
  simp only [execAll.eq_def]
  simp only [List.forIn_cons, List.forIn_nil, ← Array.forIn_toList, List.toList_toArray]
  simp only [exec.eq_def]
  simp [staticStatement, ReaderT.pure, StateT.pure, Except.pure, pure, ReaderT.bind, StateT.bind, bind, Except.bind]

theorem acceptCallB_eq {st : Statement} {n : String} (h : acceptCallB st n = true) :
    st = Statement.ifThen (BooleanExpr.call n) #[.static .exitAccept] #[.static .exitReject] := by
  unfold acceptCallB at h
  split at h
  · rename_i m ts fs
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i h1 h2
      cases ts; cases fs
      simp only [List.toArray] at *
      subst h1; subst h2; rfl
    · cases h
  · cases h

theorem returnTrueB_eq {p : RoutingPolicy} (h : returnTrueB p = true) :
    p.statements = #[.static .returnTrue] := by
  unfold returnTrueB at h
  split at h
  · rename_i h1
    cases hs : p.statements
    rw [hs] at h1
    simp only at h1
    subst h1; rfl
  · cases h

/-- The export policy of a session that passes `exportIdB` accepts every route unchanged. -/
theorem export_process {k : Router} {s : Bgp.Session} (h : exportIdB k s = true)
    (ctx : Context) (hctx : ctx.config = k.config) (out : Route) :
    ∃ pol, k.config.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
      Policy.process ctx pol out = .ok { accepted := true, output := out } := by
  unfold exportIdB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h1
  · rename_i pol hpol
    split at h1
    · rename_i st hst
      split at h2
      · rename_i cp hcp
        refine ⟨pol, hpol, process_id ctx pol cp out ?_ (by rw [hctx]; exact hcp) (returnTrueB_eq h2)⟩
        rw [← acceptCallB_eq h1]
        cases hs : pol.statements
        rw [hs] at hst
        simp only at hst
        subst hst; rfl
      · cases h2
    · cases h1
  · cases h1

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem export_eq {k : Router} {s : Bgp.Session} (h : exportIdB k s = true) (r : Route) :
    Bgp.exportRoute k.config s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  unfold Bgp.exportRoute
  cases hp : Bgp.preExport s r with
  | none => rfl
  | some pre =>
    obtain ⟨pol, hpol, hproc⟩ := export_process h (Bgp.policyContext k.config s .out r) rfl pre
    simp only [hpol, hproc, bind, Except.bind, pure, Except.pure, Option.map_some]
    rfl

theorem exportMain_eq {k : Router} {s : Bgp.Session} (h : exportIdB k s = true) (r : Route)
    (hg : r.generated = false) (f : Route → Option RoutingPolicy) :
    Bgp.exportMainRibRoute k.config s r f = .ok (some (Bgp.postExport s none
      (Bgp.fromMainRib r s.localEnd.process.routerId (some s.localIp)
        (Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp))
        (if s.isEbgp then .bgp else .ibgp) .redistribute))) := by
  unfold Bgp.exportMainRibRoute
  simp only [hg, Bool.false_eq_true, ite_false]
  obtain ⟨pol, hpol, hproc⟩ := export_process h (Bgp.policyContext k.config s .out r) rfl
    (Bgp.fromMainRib r s.localEnd.process.routerId (some s.localIp)
        (Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp))
        (if s.isEbgp then .bgp else .ibgp) .redistribute)
  simp only [hpol, hproc, bind, Except.bind, pure, Except.pure]
  rfl

theorem empty_contains (c : Community) : (({} : CommunitySet).contains c) = false := by
  simp [CommunitySet.contains]

theorem preExport_some {s : Bgp.Session} {r : Route} {a : BgpAttrs} (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) (ha : r.bgp = some a)
    (hc : a.communities = {}) : (Bgp.preExport s r).isSome = true := by
  unfold Bgp.preExport
  simp [ha, hc, he, hm, Bgp.allowAsPathOut, empty_contains, guard, bind, Option.bind,
    Bgp.preExport.reflectedClusterList]

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem preExport_spec {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    r.bgp.isSome = true ∧ pre.network = r.network ∧ pre.nextHop = .discard ∧
      pre.generated = r.generated ∧ pre.asPath = r.asPath ∧ pre.nonRouting = false := by
  unfold Bgp.preExport at h
  cases ha : r.bgp with
  | none => simp [ha, bind, Option.bind] at h
  | some a =>
    simp only [ha, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨a1, ha1, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    simp only [Option.some.injEq] at ha1
    subst ha1
    simp only [Option.some.injEq, pure] at h
    subst h
    simp [Route.asPath, ha]

theorem postExport_spec {s : Bgp.Session} {nh : Option Ip} {pre : Route} (he : s.isEbgp = true)
    (hc1 : s.localEnd.af.capabilities.sendCommunity = false)
    (hc2 : s.localEnd.af.capabilities.sendExtendedCommunity = false) :
    let q := Bgp.postExport s nh pre
    q.network = pre.network ∧ q.asPath = #[AsSet.single s.localAs] ++ pre.asPath ∧
      q.communities = {} ∧ q.bgp.isSome = true ∧ q.generated = pre.generated ∧
      q.nonRouting = pre.nonRouting ∧
      (pre.nextHop = .discard → q.nextHop = .ip s.localIp) ∧
      (∀ ip, pre.nextHop = .ip ip → q.nextHop = .ip ip) ∧
      q.bgp.map (·.weight) = some 0 ∧ q.bgp.map (·.localPreference) = some 100 ∧
      q.protocol = (if pre.protocol == .aggregate then .bgp else pre.protocol) := by
  intro q
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, ?_, ?_, rfl, by simp [q, Bgp.postExport, he, BgpAttrs.defaultLocalPreference], by simp [q, Bgp.postExport, he]⟩
  · simp only [q, Bgp.postExport, he, ite_true, Route.asPath, Option.map_some, Option.getD_some]
    cases pre.bgp <;> rfl
  · simp [q, Bgp.postExport, he, hc1, hc2, Route.communities, Bgp.dropNonTransitive, CommunitySet.filter]
  · intro hd
    simp [q, Bgp.postExport, hd, Route.nextHopIp?, he]
  · intro ip hd
    simp [q, Bgp.postExport, hd, Route.nextHopIp?]

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- What an import over a session without import policy gives. -/
theorem import_spec {c : Configuration} {s : Bgp.Session} {y z : Route}
    (hp : s.localEnd.af.importPolicy = none) (he : s.isEbgp = true)
    (h : Bgp.importRoute c s y = .ok (some z)) :
    ∃ a, y.bgp = some a ∧ Bgp.AsPath.containsAs a.asPath s.localAs = false ∧
      z.network = y.network ∧ z.asPath = y.asPath ∧ z.communities = y.communities ∧
      z.generated = y.generated ∧ z.nonRouting = y.nonRouting ∧ (∀ ip, y.nextHop = .ip ip → z.nextHop = .ip ip) ∧
      z.protocol = .bgp ∧ z.bgp = some { a with
        receivedFrom := .ip s.remoteIp, srcProtocol := some .bgp, originMechanism := .learned
        receivedFromRouteReflectorClient := false } := by
  unfold Bgp.importRoute at h
  cases ha : y.bgp with
  | none => simp [ha, pure, Except.pure] at h
  | some a =>
    simp only [ha] at h
    by_cases hc : Bgp.AsPath.containsAs a.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ite_false] at h
      cases hn : y.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some ip =>
        simp only [hn, hp, Option.bind_none, he, ite_true, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at h
        subst h
        refine ⟨a, rfl, by simpa using hc, rfl, by simp [Route.asPath, ha], by simp [Route.communities, ha],
          rfl, rfl, ?_, by simp, by simp⟩
        intro ip2 hip2
        simp [Route.nextHopIp?, hip2] at hn
        simp [hn]

/-- An import succeeds when the path does not have the local AS. -/
theorem import_some {c : Configuration} {s : Bgp.Session} {y : Route} {a : BgpAttrs} {ip : Ip}
    (hp : s.localEnd.af.importPolicy = none) (ha : y.bgp = some a)
    (hc : Bgp.AsPath.containsAs a.asPath s.localAs = false) (hn : y.nextHop = .ip ip) :
    ∃ z, Bgp.importRoute c s y = .ok (some z) := by
  unfold Bgp.importRoute
  simp [ha, hc, hn, hp, Route.nextHopIp?, pure, Except.pure]

end FatTree.Plain.K20.Proof
