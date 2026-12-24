import experiments.fattree.runs.trial.Policy

/-!
# How a route moves over one eBGP session of the fat tree

Under the policy `plain`, a router sends each of its best paths unchanged by policy (the default
export policy), prepends its AS, and drops the communities; the receiver keeps it unless its
own AS is on the path.
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- What a router sends over a session without add-path, from the BGP RIB only, with no route
generated for the neighbor: exports of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hebr : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
        simp only [hebr, ↓reduceIte] at hpairs
        simp [bind, Except.bind, pure, Except.pure] at hpairs
        subst hpairs
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
        split at hws
        · obtain ⟨o, ho, hws⟩ := bind_ok hws
          simp only [pure, Except.pure, Except.ok.injEq] at hws
          subst hws
          cases o with
          | none => simp at hq
          | some r'' =>
            have hq' : r = x ∧ r' = r'' := by simpa using hq
            have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by rw [hyr, hq'.2]; exact ho
            have hx := Array.mem_toList_iff.mp hx
            rw [hadd] at hx
            exact ⟨x, hx, ho'⟩
        · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · obtain ⟨g, hg, _⟩ := mem_collect hgens hy
      rw [hgen] at hg; simp at hg

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The session facts this file needs, for the session `s` over which router `k` (with
configuration `c`) sends. -/
structure SendOk (k : Router) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  allow : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  sendC : s.localEnd.af.capabilities.sendCommunity = false
  sendE : s.localEnd.af.capabilities.sendExtendedCommunity = false
  pol : ∃ pol C pc, k.config.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    exportShape pol = some C ∧ k.config.routingPolicies.find? C = some pc ∧ trueShape pc = true

theorem preExport_some {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} (hb : x.bgp = some attrs)
    (hebgp : s.isEbgp = true) (hallow : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) :
    ∃ pre a', Bgp.preExport s x = some pre ∧ pre.network = x.network ∧
      pre.nextHop = .discard ∧ pre.protocol = .bgp ∧ pre.generated = x.generated ∧
      pre.bgp = some a' ∧ a'.asPath = attrs.asPath := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, hebgp, hallow, hna, hne, Bgp.allowAsPathOut, guard]

theorem preExport_props {s : Bgp.Session} {x pre : Route} (h : Bgp.preExport s x = some pre)
    (hebgp : s.isEbgp = true) :
    ∃ attrs a', x.bgp = some attrs ∧ pre.bgp = some a' ∧ a'.asPath = attrs.asPath ∧
      pre.network = x.network ∧ pre.nextHop = .discard ∧ pre.protocol = .bgp ∧
      pre.generated = x.generated ∧ pre.nonRouting = false := by
  unfold Bgp.preExport at h
  cases hb : x.bgp with
  | none => simp [hb] at h
  | some attrs =>
    simp only [hb, hebgp, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨_, rfl, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    subst h
    exact ⟨attrs, _, rfl, rfl, rfl, rfl, rfl, by simp, rfl, rfl⟩

theorem exportRoute_some {k : Router} {s : Bgp.Session} (hs : SendOk k s) {x e : Route}
    (h : Bgp.exportRoute k.config s x = .ok (some e)) :
    ∃ pre, Bgp.preExport s x = some pre ∧ e = Bgp.postExport s x.nextHopIp? pre := by
  obtain ⟨pol, C, pc, hpol, hC, hpc, ht⟩ := hs.pol
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s x with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    have hp := process_accept_all (Bgp.policyContext k.config s .out x) pol pc C pre
      (exportShape_eq hC) (trueShape_eq ht) hpc
    simp [hpre, hpol, hp, bind, Except.bind, pure, Except.pure] at h
    exact ⟨pre, rfl, h.symm⟩

theorem exportRoute_of_pre {k : Router} {s : Bgp.Session} (hs : SendOk k s) {x pre : Route}
    (h : Bgp.preExport s x = some pre) :
    Bgp.exportRoute k.config s x = .ok (some (Bgp.postExport s x.nextHopIp? pre)) := by
  obtain ⟨pol, C, pc, hpol, hC, hpc, ht⟩ := hs.pol
  have hp := process_accept_all (Bgp.policyContext k.config s .out x) pol pc C pre
    (exportShape_eq hC) (trueShape_eq ht) hpc
  unfold Bgp.exportRoute
  simp [h, hpol, hp, bind, Except.bind, pure, Except.pure]

/-- What a route received over a session of the fat tree looks like: it is a best path `x`
of the sender, with the sender's AS prepended. -/
structure Recv (s : Bgp.Session) (x z : Route) : Prop where
  network : z.network = x.network
  asPath : z.asPath = #[AsSet.single s.remoteAs] ++ x.asPath
  generated : z.generated = x.generated
  bgp : z.bgp.isSome = true
  comms : ∀ c, z.communities.contains c = false
  weight : (z.bgp.getD {}).weight = 0
  lp : (z.bgp.getD {}).localPreference = 100
  protocol : z.protocol = .bgp
  mech : (z.bgp.getD {}).originMechanism = .learned
  from_ : z.bgp.map (·.receivedFrom) = some (.ip s.remoteIp)
  nextHop : z.nextHop = .ip s.remoteIp
  nonRouting : z.nonRouting = false
  noLoop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ x.asPath) s.localAs = false

theorem import_recv {c : Configuration} {s : Bgp.Session} (hebgp : s.isEbgp = true)
    (hsC : s.reverse.localEnd.af.capabilities.sendCommunity = false)
    (hsE : s.reverse.localEnd.af.capabilities.sendExtendedCommunity = false)
    (himp : s.localEnd.af.importPolicy = none) {x pre z : Route}
    (hpre : Bgp.preExport s.reverse x = some pre)
    (hz : Bgp.importRoute c s (Bgp.postExport s.reverse x.nextHopIp? pre) = .ok (some z)) :
    Recv s x z := by
  have hebgp' : s.reverse.isEbgp = true := hebgp
  obtain ⟨attrs, a', hx, hp, hpa, hpn, hpnh, hpp, hpg, hpnr⟩ := preExport_props hpre hebgp'
  unfold Bgp.importRoute at hz
  simp only [Bgp.postExport, hebgp', hsC, hsE, hp, Option.getD_some] at hz
  simp [himp, pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Route.nextHopIp?, hpnh] at hz
  split at hz
  · cases hz
  · rename_i hloop
    simp only [Except.ok.injEq, Option.some.injEq] at hz
    subst hz
    simp only [Bgp.Session.reverse] at hloop
    constructor <;> simp_all [Route.asPath, Route.communities, Bgp.dropNonTransitive, CommunitySet.filter, CommunitySet.contains, Bgp.Session.reverse, BgpAttrs.defaultLocalPreference]

theorem import_some {c : Configuration} {s : Bgp.Session} (hebgp : s.isEbgp = true)
    (hsC : s.reverse.localEnd.af.capabilities.sendCommunity = false)
    (hsE : s.reverse.localEnd.af.capabilities.sendExtendedCommunity = false)
    (himp : s.localEnd.af.importPolicy = none) {x pre : Route}
    (hpre : Bgp.preExport s.reverse x = some pre)
    (hloop : Bgp.AsPath.containsAs (#[AsSet.single s.remoteAs] ++ x.asPath) s.localAs = false) :
    ∃ z, Bgp.importRoute c s (Bgp.postExport s.reverse x.nextHopIp? pre) = .ok (some z) := by
  have hebgp' : s.reverse.isEbgp = true := hebgp
  obtain ⟨attrs, a', hx, hp, hpa, hpn, hpnh, hpp, hpg, hpnr⟩ := preExport_props hpre hebgp'
  have hxa : x.asPath = attrs.asPath := by simp [Route.asPath, hx]
  unfold Bgp.importRoute
  simp only [Bgp.postExport, hebgp', hsC, hsE, hp, Option.getD_some]
  simp [himp, pure, Except.pure, bind, Except.bind, Route.nextHopIp?, hpnh]
  rw [hpa, ← hxa]
  simp only [Bgp.Session.reverse]
  simp [hloop]

end FatTree.Sol
