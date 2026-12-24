import experiments.fattree.runs.trial.Defs

/-!
# How a route for the destination moves over a session under `plain`

Export prepends the sender's AS, resets weight, local preference and communities, and sets the
next hop to the sender's address; import refuses paths with the receiver's AS and keeps the
rest.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-- What an export over an eBGP session without communities gives. -/
structure Exported (s : Bgp.Session) (r : Route) (asPath : AsPath) (e : Route) : Prop where
  network : e.network = r.network
  generated : e.generated = r.generated
  nonRouting : e.nonRouting = false
  protocol : e.protocol = .bgp
  nextHop : e.nextHop = .ip s.localIp
  attrs : ∃ a, e.bgp = some a ∧ a.asPath = #[AsSet.single s.localAs] ++ asPath ∧
    a.communities = {} ∧ a.weight = 0 ∧ a.localPreference = 100

theorem exportRoute_plain {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy}
    {r : Route} {attrs : BgpAttrs}
    (hE : s.isEbgp = true) (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hsc : s.localEnd.af.capabilities.sendCommunity = false)
    (hsx : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hshape : acceptAllShape c pol = true)
    (hb : r.bgp = some attrs) (hc : attrs.communities = {}) :
    ∃ e, Bgp.exportRoute c s r = .ok (some e) ∧ Exported s r attrs.asPath e := by
  have hpre : ∃ pre, Bgp.preExport s r = some pre ∧ pre.network = r.network ∧
      pre.generated = r.generated ∧ pre.nonRouting = false ∧ pre.protocol = .bgp ∧
      pre.nextHop = .discard ∧ ∃ a, pre.bgp = some a ∧ a.asPath = attrs.asPath ∧
        a.communities = attrs.communities := by
    unfold Bgp.preExport
    simp [hb, hE, hmode, hc, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList, bind, CommunitySet.contains,
      Option.bind, guard, failure, pure]

  obtain ⟨pre, hpre, hnet, hgen, hnr, hproto, hnh, a, ha, hasp, hcom⟩ := hpre
  refine ⟨Bgp.postExport s r.nextHopIp? pre, ?_, ?_⟩
  · unfold Bgp.exportRoute
    rw [hpre]
    simp only [hpol]
    rw [process_acceptAll hshape]
    rfl

  · refine ⟨by simp [Bgp.postExport, hnet], by simp [Bgp.postExport, hgen],
      by simp [Bgp.postExport, hnr], ?_, ?_, ?_⟩
    · simp [Bgp.postExport, hproto]
    · simp [Bgp.postExport, Route.nextHopIp?, hnh, hE]
    · refine ⟨_, rfl, ?_, ?_, rfl, by simp [Bgp.postExport, hE, BgpAttrs.defaultLocalPreference]⟩
      · simp [Bgp.postExport, ha, hE, hasp]
      · simp [Bgp.postExport, ha, hsc, hsx, Bgp.dropNonTransitive, CommunitySet.filter]

/-- The route an import over session `s` gives. -/
def importedRoute (s : Bgp.Session) (nh : Ip) (e : Route) (a : BgpAttrs) : Route :=
  { e with
    admin := Bgp.adminCost s.localEnd.process RoutingProtocol.bgp
    nextHop := NextHop.ip nh
    protocol := RoutingProtocol.bgp
    bgp := some { a with
      receivedFrom := ReceivedFrom.ip s.remoteIp
      srcProtocol := some RoutingProtocol.bgp
      originMechanism := OriginMechanism.learned
      receivedFromRouteReflectorClient := false } }

/-- What an import over an eBGP session without import policy gives. -/
theorem importRoute_plain {c : Configuration} {s : Bgp.Session} {e : Route} {a : BgpAttrs}
    {nh : Ip} (hE : s.isEbgp = true) (hip : s.localEnd.af.importPolicy = none)
    (hb : e.bgp = some a) (hnh : e.nextHop = .ip nh) :
    Bgp.importRoute c s e = .ok (if Bgp.AsPath.containsAs a.asPath s.localAs then none else
      some (importedRoute s nh e a)) := by
  unfold Bgp.importRoute
  by_cases hcon : Bgp.AsPath.containsAs a.asPath s.localAs = true
  · simp [hb, hcon, pure, Except.pure, bind, Except.bind]
  · simp [hb, hcon, hE, hip, Route.nextHopIp?, hnh, pure, Except.pure, bind, Except.bind,
      importedRoute]

end FatTree.Plain.K20.Proof
