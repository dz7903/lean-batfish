import experiments.fattree.runs.trial.Basic

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- The route a plain eBGP session prepares for `r` before its export policy. -/
def preRoute (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) : Route :=
  { r with
    nextHop := .discard, protocol := .bgp, nonRouting := false, nonForwarding := false
    admin := Bgp.adminCost s.remoteEnd.process .bgp, tag := unsetRouteTag
    metric := if attrs.receivedFrom == .self then r.metric else 0
    bgp := some { attrs with
      srcProtocol := some r.protocol
      originatorIp := s.localEnd.process.routerId
      clusterList := #[] } }

/-- The route a plain eBGP session sends for `r`. -/
def sentRoute (s : Bgp.Session) (r : Route) (attrs : BgpAttrs) : Route :=
  { preRoute s r attrs with
    nextHop := .ip s.localIp
    bgp := some { attrs with
      srcProtocol := some r.protocol
      originatorIp := s.localEnd.process.routerId
      clusterList := #[]
      asPath := #[AsSet.single s.localAs] ++ attrs.asPath
      weight := 0
      communities := {}
      localPreference := 100
      pathId := none } }

/-- Conditions of a plain eBGP session (seen from the sender). -/
structure PlainSession (c : Configuration) (s : Bgp.Session) : Prop where
  shape : exportShapeB c s.localEnd.af.exportPolicy = true
  ebgp : s.isEbgp = true
  mode : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  sc : s.localEnd.af.capabilities.sendCommunity = false
  sec : s.localEnd.af.capabilities.sendExtendedCommunity = false

theorem preExport_eq {s : Bgp.Session} (hE : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always) {r : Route}
    {attrs : BgpAttrs} (hb : r.bgp = some attrs) (hcomm : attrs.communities = {}) :
    Bgp.preExport s r = some (preRoute s r attrs) := by
  unfold Bgp.preExport
  simp [hb, hcomm, hE, hmode, Bgp.allowAsPathOut, CommunitySet.contains,
    Bgp.preExport.reflectedClusterList, bind, Option.bind, guard, failure, pure, preRoute]

theorem export_eq {c : Configuration} {s : Bgp.Session} (hs : PlainSession c s) {r : Route}
    {attrs : BgpAttrs} (hb : r.bgp = some attrs) (hcomm : attrs.communities = {}) :
    Bgp.exportRoute c s r = .ok (some (sentRoute s r attrs)) := by
  obtain ⟨pol, n, q, hpol, hst, hq, hqs⟩ := exportShape_spec hs.shape
  unfold Bgp.exportRoute
  rw [preExport_eq hs.ebgp hs.mode hb hcomm]
  simp only []
  rw [hpol]
  simp only [process_export (ctx := Bgp.policyContext c s .out r) hst hq hqs, bind, Except.bind, pure, Except.pure]
  simp [Bgp.postExport, sentRoute, preRoute, Route.nextHopIp?, hs.sc, hs.sec, hs.ebgp,
    Bgp.dropNonTransitive, CommunitySet.filter, hcomm]
  rfl


/-- The route a router makes of `z`, received over an eBGP session `s` without import policy. -/
def recvRoute (s : Bgp.Session) (z : Route) (a : BgpAttrs) (nh : Ip) : Route :=
  { z with
    admin := Bgp.adminCost s.localEnd.process .bgp, nextHop := .ip nh, protocol := .bgp
    bgp := some { a with
      receivedFrom := .ip s.remoteIp
      srcProtocol := some .bgp
      originMechanism := .learned
      receivedFromRouteReflectorClient := false } }

theorem import_eq {c : Configuration} {s : Bgp.Session} (hE : s.isEbgp = true)
    (himp : s.localEnd.af.importPolicy = none) {z : Route} {a : BgpAttrs} (hb : z.bgp = some a)
    (hc : Bgp.AsPath.containsAs a.asPath s.localAs = false) {nh : Ip} (hnh : z.nextHopIp? = some nh) :
    Bgp.importRoute c s z = .ok (some (recvRoute s z a nh)) := by
  unfold Bgp.importRoute
  simp [hb, hc, hnh, hE, himp, recvRoute, pure, Except.pure, bind, Except.bind]

theorem import_inv {c : Configuration} {s : Bgp.Session} (hE : s.isEbgp = true)
    (himp : s.localEnd.af.importPolicy = none) {z w : Route}
    (h : Bgp.importRoute c s z = .ok (some w)) :
    ∃ a nh, z.bgp = some a ∧ Bgp.AsPath.containsAs a.asPath s.localAs = false ∧
      z.nextHopIp? = some nh ∧ w = recvRoute s z a nh := by
  unfold Bgp.importRoute at h
  cases hb : z.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some a =>
    cases hc : Bgp.AsPath.containsAs a.asPath s.localAs with
    | true => simp [hb, hc, pure, Except.pure] at h
    | false =>
      cases hnh : z.nextHopIp? with
      | none => simp [hb, hc, hnh, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | some nh =>
        refine ⟨a, nh, rfl, hc, rfl, ?_⟩
        simp [hb, hc, hnh, hE, himp, pure, Except.pure, bind, Except.bind] at h
        rw [← h]; rfl

end FatTreeProof
