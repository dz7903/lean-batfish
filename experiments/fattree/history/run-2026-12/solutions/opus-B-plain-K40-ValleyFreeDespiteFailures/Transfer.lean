import experiments.fattree.runs.trial.Defs

/-!
# How a route for the destination moves over one session

Under the checks, export is pre-export then post-export (the export policy accepts everything
and changes nothing), and import adds the session's attributes.
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy FatTree

set_option maxRecDepth 20000 in
theorem process_acceptAll (ctx : Context) (pol q : RoutingPolicy) (nm : String) (out : Route)
    (hpol : pol.statements = #[.ifThen (.call nm) #[.static .exitAccept] #[.static .exitReject]])
    (hq : ctx.config.routingPolicies.find? nm = some q)
    (hqs : q.statements = #[.static .returnTrue]) :
    process ctx pol out = .ok ⟨true, out⟩ := by
  obtain ⟨pn, ps⟩ := pol
  obtain ⟨qn, qs⟩ := q
  simp only at hpol hqs
  subst hpol hqs
  unfold process
  rw [show policyFuel = (policyFuel - 4) + 1 + 1 + 1 + 1 by decide]
  simp only [callPolicy, exec, eval, execAll, lookupPolicy, staticStatement]
  simp [hq, ReaderT.run, StateT.run, ReaderT.bind, StateT.bind, Except.bind, ReaderT.pure,
    StateT.pure, Except.pure, ReaderT.read, modify, modifyGet, MonadStateOf.modifyGet, bind,
    pure, read, get, getThe, MonadStateOf.get, MonadReaderOf.read, MonadReader.read, readThe]
  rfl

theorem isStaticOnly_eq {t : StaticStatementType} {xs : Array Statement}
    (h : isStaticOnly t xs = true) : xs = #[.static t] := by
  obtain ⟨l⟩ := xs
  unfold isStaticOnly at h
  simp only at h
  split at h
  · rename_i t' hl
    simp only [beq_iff_eq] at h
    subst h; rfl
  · cases h

theorem acceptCall?_eq {st : Statement} {nm : String} (h : acceptCall? st = some nm) :
    st = .ifThen (.call nm) #[.static .exitAccept] #[.static .exitReject] := by
  unfold acceptCall? at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq] at h
      subst h
      rw [isStaticOnly_eq hc.1, isStaticOnly_eq hc.2]
    · cases h
  · cases h

theorem acceptAll_spec {c : Configuration} {name : String} (h : acceptAllB c name = true) :
    ∃ pol, c.routingPolicies.find? name = some pol ∧
      ∀ ctx : Context, ctx.config = c → ∀ out, process ctx pol out = .ok ⟨true, out⟩ := by
  unfold acceptAllB at h
  split at h
  · cases h
  · rename_i pol hpol
    refine ⟨pol, hpol, fun ctx hctx out => ?_⟩
    split at h
    · rename_i st hst
      split at h
      · rename_i nm hnm
        split at h
        · rename_i q hq
          have hps : pol.statements = #[st] := by
            rw [← Array.toArray_toList (xs := pol.statements), hst]
          rw [acceptCall?_eq hnm] at hps
          exact process_acceptAll ctx pol q nm out hps (hctx ▸ hq) (isStaticOnly_eq h)
        · cases h
      · cases h
    · cases h

/-- Export under an accept-all policy. -/
theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} (r : Route)
    (h : acceptAllB c s.localEnd.af.exportPolicy = true) :
    Bgp.exportRoute c s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  obtain ⟨pol, hfind, hproc⟩ := acceptAll_spec h
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => simp [pure, Except.pure]
  | some pre =>
    simp only [hfind, bind, Except.bind]
    rw [hproc _ rfl pre]
    simp [pure, Except.pure]

/-- Import without an import policy. -/
theorem importRoute_eq {c : Configuration} {s : Bgp.Session} (r : Route) (attrs : BgpAttrs)
    (hb : r.bgp = some attrs) (nh : Ip) (hnh : r.nextHopIp? = some nh)
    (hpol : s.localEnd.af.importPolicy = none) :
    Bgp.importRoute c s r = .ok (if Bgp.AsPath.containsAs attrs.asPath s.localAs then none else
      some { r with
        admin := Bgp.adminCost s.localEnd.process (if s.isEbgp then .bgp else .ibgp)
        nextHop := .ip nh, protocol := if s.isEbgp then .bgp else .ibgp
        bgp := some { attrs with
          receivedFrom := .ip s.remoteIp, srcProtocol := some (if s.isEbgp then .bgp else .ibgp)
          originMechanism := .learned
          receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }) := by
  unfold Bgp.importRoute
  simp only [hb, hnh, hpol, Option.bind_none]
  split <;> simp_all [pure, Except.pure, bind, Except.bind]

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy FatTree

/-- What a route for the destination looks like after it moves over session `s` from a router
of AS `asU`, starting from attributes `a` of route `r`. -/
structure Imported (s : Bgp.Session) (asU : Nat) (r : Route) (a : BgpAttrs) (y : Route) : Prop where
  path : y.asPath = #[AsSet.single asU] ++ a.asPath
  bgp : y.bgp.isSome = true
  gen : y.generated = r.generated
  comm : y.communities = {}
  net : y.network = r.network
  proto : y.protocol = .bgp
  weight : (y.bgp.getD {}).weight = 0
  lp : (y.bgp.getD {}).localPreference = 100
  mech : (y.bgp.getD {}).originMechanism = .learned
  recv : y.bgp.map (·.receivedFrom) = some (.ip s.remoteIp)
  nh : y.nextHop = .ip s.remoteIp
  nonRouting : y.nonRouting = false

theorem linkCheck_spec {N : Network} {v : Fin N.size} {l : BgpLink} (h : linkCheck N v l = true) :
    ∃ hs : l.sender < N.size,
    (⟨l.sender, hs⟩ : Fin N.size) ≠ v ∧ l.session.isEbgp = true ∧ l.session.localAs = asn N v ∧
      l.session.remoteAs = asn N ⟨l.sender, hs⟩ ∧ asn N ⟨l.sender, hs⟩ ≠ asn N v ∧
      l.session.localEnd.af.importPolicy = none ∧
      acceptAllB N.routers[l.sender].config l.session.remoteEnd.af.exportPolicy = true ∧
      l.session.remoteEnd.af.capabilities.sendCommunity = false ∧
      l.session.remoteEnd.af.capabilities.sendExtendedCommunity = false ∧
      l.session.remoteEnd.af.capabilities.allowRemoteAsOut = .always ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      l.session.remoteEnd.peer.generatedRoutes = #[] ∧
      N.routers[l.sender].bgp.isSome = true ∧
      dist N v ≤ dist N ⟨l.sender, hs⟩ + 1 ∧
      (dist N ⟨l.sender, hs⟩ + 1 = dist N v →
        canonD (dist N v) = (tierA (asn N ⟨l.sender, hs⟩), dist N ⟨l.sender, hs⟩) ::
          canonD (dist N ⟨l.sender, hs⟩) ∧
        dist N v ∉ (canonD (dist N ⟨l.sender, hs⟩)).map (·.2)) ∧
      ∃ b ∈ N.routers[v].base, b.network = Prefix.make l.session.remoteIp b.network.len ∧
        b.nonRouting = false := by
  unfold linkCheck at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq,
      Bool.not_eq_true', Option.isNone_iff_eq_none, Array.isEmpty_iff, Bool.or_eq_true,
      List.contains_iff_mem, Array.any_eq_true', and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
    refine ⟨hs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_, ?_⟩
    · intro hd
      rcases h16 with h16 | h16
      · exact absurd hd h16
      · exact ⟨h16.1, by simpa using h16.2⟩
    · obtain ⟨b, hb, hb1, hb2⟩ := h17
      exact ⟨b, hb, hb1, hb2⟩
  · cases h

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy FatTree

theorem preExport_eq {s : Bgp.Session} {r : Route} {a : BgpAttrs} (hb : r.bgp = some a)
    (hc : a.communities = {}) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre ∧ pre.nextHop = .discard ∧ pre.protocol = .bgp ∧
      pre.bgp = some (BgpAttrs.mk a.asPath a.communities a.localPreference a.weight a.originType
        s.localEnd.process.routerId #[] a.receivedFrom a.receivedFromRouteReflectorClient
        (some r.protocol) a.originMechanism a.pathId) ∧
      pre.network = r.network ∧ pre.generated = r.generated ∧ pre.nonRouting = false := by
  unfold Bgp.preExport
  simp [hb, hc, he, hm, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList,
    CommunitySet.contains, bind, Option.bind, guard, pure, failure]

end FatTreeVF

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Policy FatTree

theorem transfer {N : Network} {v : Fin N.size} {l : BgpLink} (hl : linkCheck N v l = true)
    {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (hc : a.communities = {}) :
    ∃ hs : l.sender < N.size, ∃ e,
      Bgp.exportRoute N.routers[l.sender].config l.session.reverse r = .ok (some e) ∧
      (Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath) (asn N v) = true →
        Bgp.importRoute N.routers[v].config l.session e = .ok none) ∧
      (Bgp.AsPath.containsAs (#[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath) (asn N v) = false →
        ∃ y, Bgp.importRoute N.routers[v].config l.session e = .ok (some y) ∧
          Imported l.session (asn N ⟨l.sender, hs⟩) r a y) := by
  obtain ⟨hs, _, he, hlas, hras, _, himp, hacc, hsc, hsec, hmode, _, _, _, _, _, _, _⟩ :=
    linkCheck_spec hl
  refine ⟨hs, ?_⟩
  have he' : l.session.reverse.isEbgp = true := he
  obtain ⟨pre, hpre, hpnh, hpproto, hpbgp, hpnet, hpgen, hpnr⟩ :=
    preExport_eq (s := l.session.reverse) hb hc he' hmode
  have hexp := exportRoute_eq (c := N.routers[l.sender].config) (s := l.session.reverse) r hacc
  rw [hpre] at hexp
  refine ⟨_, hexp, ?_⟩
  simp only [Option.map_some] at hexp ⊢
  have hnhip : (Bgp.postExport l.session.reverse r.nextHopIp? pre).nextHopIp? =
      some l.session.remoteIp := by
    simp [Bgp.postExport, Route.nextHopIp?, hpnh, he, Bgp.Session.reverse]
  have hbgp : (Bgp.postExport l.session.reverse r.nextHopIp? pre).bgp = some
      { asPath := #[AsSet.single (asn N ⟨l.sender, hs⟩)] ++ a.asPath, communities := {},
        localPreference := 100, weight := 0, originType := a.originType,
        originatorIp := l.session.remoteEnd.process.routerId, clusterList := #[],
        receivedFrom := a.receivedFrom,
        receivedFromRouteReflectorClient := a.receivedFromRouteReflectorClient,
        srcProtocol := some r.protocol, originMechanism := a.originMechanism, pathId := none } := by
    simp [Bgp.postExport, hpbgp, he, Bgp.Session.reverse, hras, hsc, hsec,
      Bgp.dropNonTransitive, CommunitySet.filter, BgpAttrs.defaultLocalPreference]
  have himp' := importRoute_eq (c := N.routers[v].config) (s := l.session) _ _ hbgp _ hnhip himp
  rw [himp']
  simp only [hlas]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  simp only [h]
  refine ⟨_, rfl, ?_⟩
  constructor <;> simp [Route.asPath, Route.communities, Bgp.postExport, hpgen, hpnet, he, hpproto, hpnr]
