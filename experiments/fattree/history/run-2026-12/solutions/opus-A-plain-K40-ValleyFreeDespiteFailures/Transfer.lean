import experiments.fattree.runs.trial.PolicyId

/-! How a route moves over one eBGP session of the `plain` fat tree. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model

/-- What a route learned over a session looks like. -/
structure Shaped (r : Route) (a : BgpAttrs) : Prop where
  bgp : r.bgp = some a
  weight : a.weight = 0
  lp : a.localPreference = 100
  comm : a.communities = {}
  proto : r.protocol = .bgp
  gen : r.generated = false

theorem preExport_eq {s : Bgp.Session} {r : Route} {a : BgpAttrs} (hb : r.bgp = some a)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hc : a.communities = {}) :
    Bgp.preExport s r = some { r with
      nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false
      admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
      metric := if a.receivedFrom == .self then r.metric else 0
      bgp := some { a with srcProtocol := some r.protocol, originatorIp := s.localEnd.process.routerId
                           clusterList := #[] } } := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, he, hm, hc, Bgp.allowAsPathOut, CommunitySet.contains, guard, bind, Option.bind]

theorem exportRoute_some {c : Configuration} {s : Bgp.Session} {r : Route} {a : BgpAttrs}
    (hb : r.bgp = some a) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) (hc : a.communities = {})
    {P : RoutingPolicy} (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hshape : expShape c P.statements = true) :
    ∃ pre, Bgp.preExport s r = some pre ∧
      Bgp.exportRoute c s r = .ok (some (Bgp.postExport s r.nextHopIp? pre)) := by
  refine ⟨_, preExport_eq hb he hm hc, ?_⟩
  unfold Bgp.exportRoute
  rw [preExport_eq hb he hm hc]
  simp only [hP]
  rw [process_expShape (ctx := Bgp.policyContext c s .out r) hshape]
  rfl

/-- The shape of an exported route. -/
theorem exportRoute_shape {c : Configuration} {s : Bgp.Session} {r y : Route} {a : BgpAttrs}
    (hb : r.bgp = some a) (hc : a.communities = {})
    (h : Bgp.exportRoute c s r = .ok (some y)) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hsc : s.localEnd.af.capabilities.sendCommunity = false)
    (hsx : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    {P : RoutingPolicy} (hP : c.routingPolicies.find? s.localEnd.af.exportPolicy = some P)
    (hshape : expShape c P.statements = true) (hgen : r.generated = false) :
    ∃ a', Shaped y a' ∧
      a'.asPath = #[AsSet.single s.localAs] ++ a.asPath ∧ y.network = r.network ∧
      y.nextHop = .ip s.localIp := by
  obtain ⟨pre, hpre, hex⟩ := exportRoute_some (c := c) hb he hm hc hP hshape
  rw [hex] at h
  simp only [Except.ok.injEq, Option.some.injEq] at h
  subst h
  rw [preExport_eq hb he hm hc] at hpre
  cases hpre
  refine ⟨_, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩
  · simp [Bgp.postExport, he]; rfl
  · simp [Bgp.postExport, he, hsc, hsx, Bgp.dropNonTransitive, CommunitySet.filter]
  · simp [Bgp.postExport, he]
  · simp [Bgp.postExport, hgen]
  · simp [Bgp.postExport, he, hb]
  · simp [Bgp.postExport, Route.nextHopIp?, he]

/-- The shape of an imported route (no import policy, eBGP). -/
theorem importRoute_shape {c : Configuration} {s : Bgp.Session} {y z : Route} {a : BgpAttrs}
    (h : Bgp.importRoute c s y = .ok (some z)) (hy : Shaped y a)
    (hpol : s.localEnd.af.importPolicy = none) (he : s.isEbgp = true) :
    Bgp.AsPath.containsAs a.asPath s.localAs = false ∧
    ∃ a', Shaped z a' ∧ a'.asPath = a.asPath ∧ a'.originMechanism = .learned ∧
      a'.receivedFrom = .ip s.remoteIp ∧ z.network = y.network ∧ z.nextHop = .ip (y.nextHopIp?.getD Ip.zero) := by
  unfold Bgp.importRoute at h
  rw [hy.bgp] at h
  simp only [hpol, Option.bind_none] at h
  by_cases hc : Bgp.AsPath.containsAs a.asPath s.localAs = true
  · simp [hc, pure, Except.pure] at h
  · simp only [hc] at h
    cases hn : y.nextHopIp? with
    | none => simp [hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | some nh =>
      simp [hn, pure, Except.pure, bind, Except.bind] at h
      subst h
      refine ⟨by simpa using hc, _, ⟨rfl, hy.weight, hy.lp, hy.comm, by simp [he], hy.gen⟩,
        rfl, rfl, rfl, rfl, by simp⟩

end FatTree.Plain.K40.Proof
