import LeanBatfishLib

/-!
# Generic lemmas for the reachability proof

How BGP routes move under the trivial policies of the `plain` fat trees.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## The trivial export policy -/

theorem process_trivial_core (ctx : Context) (name n qn : String)
    (hq : ctx.config.routingPolicies.find? n = some ⟨qn, #[.static .returnTrue]⟩) (r : Route) :
    Policy.process ctx ⟨name, #[.ifThen (.call n) #[.static .exitAccept] #[.static .exitReject]]⟩ r
      = .ok { accepted := true, output := r } := by
  unfold Policy.process
  rw [show policyFuel = 252 + 1 + 1 + 1 + 1 from rfl]
  simp only [callPolicy, ← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
  rw [exec.eq_def]
  simp only []
  rw [eval.eq_def]
  simp only [lookupPolicy]
  simp only [ReaderT.run, bind, ReaderT.bind, read, readThe, MonadReaderOf.read, ReaderT.read, pure,
    ReaderT.pure, StateT.run, StateT.bind, StateT.pure, Except.bind, Except.pure, hq]
  rfl

/-- An export policy that accepts every route and writes nothing. -/
def trivialPolicy (c : Configuration) (pol : RoutingPolicy) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.call n) ts fs] =>
    (match ts.toList, fs.toList with
      | [.static .exitAccept], [.static .exitReject] => true
      | _, _ => false) &&
    (match c.routingPolicies.find? n with
      | some q => (match q.statements.toList with
        | [.static .returnTrue] => true
        | _ => false)
      | none => false)
  | _ => false

theorem process_trivial {ctx : Context} {pol : RoutingPolicy}
    (h : trivialPolicy ctx.config pol = true) (r : Route) :
    Policy.process ctx pol r = .ok { accepted := true, output := r } := by
  unfold trivialPolicy at h
  split at h
  · rename_i n ts fs hst
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i hts hfs
      split at h2
      · rename_i q hq
        split at h2
        · rename_i hqs
          obtain ⟨pn, pst⟩ := pol
          obtain ⟨qn, qst⟩ := q
          obtain ⟨pst⟩ := pst
          obtain ⟨qst⟩ := qst
          obtain ⟨ts⟩ := ts
          obtain ⟨fs⟩ := fs
          simp only at hst hqs hts hfs
          subst hst hqs hts hfs
          exact process_trivial_core ctx pn n qn hq r
        · simp at h2
      · simp at h2
    · simp at h1
  · simp at h

/-! ## Exporting and importing over a plain eBGP session -/

/-- What the lemmas need of a session over which `c`'s router sends. -/
structure PlainSession (c : Configuration) (s : Bgp.Session) : Prop where
  ebgp : s.isEbgp = true
  mode : s.localEnd.af.capabilities.allowRemoteAsOut = .always
  noComm : s.localEnd.af.capabilities.sendCommunity = false
  noExt : s.localEnd.af.capabilities.sendExtendedCommunity = false
  pol : ∃ pol, c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol ∧
    trivialPolicy c pol = true

theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} (hs : PlainSession c s) (r : Route) :
    Bgp.exportRoute c s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  obtain ⟨pol, hpol, htr⟩ := hs.pol
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => rfl
  | some pre =>
    have := process_trivial (ctx := Bgp.policyContext c s .out r) htr pre
    simp [hpol, this, bind, Except.bind, pure, Except.pure]

theorem preExport_spec {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    ∃ a, r.bgp = some a ∧ pre.network = r.network ∧ pre.nextHop = .discard ∧
      pre.bgp.map (·.asPath) = some a.asPath ∧
      pre.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ pre.generated = r.generated ∧
      pre.nonRouting = false := by
  cases hb : r.bgp with
  | none => unfold Bgp.preExport at h; simp [hb] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    unfold Bgp.preExport at h
    simp only [hb] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := h
    cases h1
    subst h
    simp

theorem preExport_some {s : Bgp.Session} {r : Route} {a : BgpAttrs} (hb : r.bgp = some a)
    (hc : a.communities = {}) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hb, hc, he, hm, CommunitySet.contains, Bgp.allowAsPathOut, guard, bind, pure]

/-- What a plain eBGP session sends. -/
structure Sent (s : Bgp.Session) (r e : Route) : Prop where
  generated : e.generated = r.generated
  nonRouting : e.nonRouting = false
  network : e.network = r.network
  nextHop : e.nextHop = .ip s.localIp
  protocol : e.protocol = .bgp
  attrs : ∃ a b, r.bgp = some a ∧ e.bgp = some b ∧ b.asPath = #[AsSet.single s.localAs] ++ a.asPath ∧
    b.communities = {} ∧ b.weight = 0 ∧ b.localPreference = 100

theorem export_spec {c : Configuration} {s : Bgp.Session} (hs : PlainSession c s) {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e)) : Sent s r e := by
  rw [exportRoute_eq hs] at h
  cases hpre : Bgp.preExport s r with
  | none => rw [hpre] at h; cases h
  | some pre =>
    rw [hpre] at h
    simp only [Option.map_some, Except.ok.injEq, Option.some.injEq] at h
    subst h
    obtain ⟨a, ha, hnet, hnh, hpath, hproto, hgen, hnr⟩ := preExport_spec hpre
    have hnh' : pre.nextHopIp? = none := by simp [Route.nextHopIp?, hnh]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Bgp.postExport, hgen]
    · simp [Bgp.postExport, hnr]
    · simp [Bgp.postExport, hnet]
    · simp [Bgp.postExport, hnh', hs.ebgp]
    · simp [Bgp.postExport, hproto, hs.ebgp]
    · refine ⟨a, _, ha, rfl, ?_, ?_, rfl, ?_⟩
      · cases hb : pre.bgp with
        | none => rw [hb] at hpath; cases hpath
        | some b =>
          rw [hb] at hpath
          simp only [Option.map_some, Option.some.injEq] at hpath
          simp [Bgp.postExport, hs.ebgp, hb, hpath]
      · simp [Bgp.postExport, hs.noComm, hs.noExt, Bgp.dropNonTransitive, CommunitySet.filter]
      · simp [Bgp.postExport, hs.ebgp, BgpAttrs.defaultLocalPreference]

theorem export_some {c : Configuration} {s : Bgp.Session} (hs : PlainSession c s) {r : Route}
    {a : BgpAttrs} (hb : r.bgp = some a) (hc : a.communities = {}) :
    ∃ e, Bgp.exportRoute c s r = .ok (some e) := by
  obtain ⟨pre, hpre⟩ := preExport_some hb hc hs.ebgp hs.mode
  rw [exportRoute_eq hs, hpre]
  exact ⟨_, rfl⟩

/-- The route a router imports over session `s` without import policy. -/
def imported (s : Bgp.Session) (e : Route) (b : BgpAttrs) (nh : Ip) : Route :=
  let proto : RoutingProtocol := if s.isEbgp then .bgp else .ibgp
  { e with
    admin := Bgp.adminCost s.localEnd.process proto, nextHop := .ip nh, protocol := proto
    bgp := some { b with
      receivedFrom := .ip s.remoteIp, srcProtocol := some proto, originMechanism := .learned
      receivedFromRouteReflectorClient := !s.isEbgp && s.localEnd.af.routeReflectorClient } }

theorem import_spec {c : Configuration} {s : Bgp.Session} (hip : s.localEnd.af.importPolicy = none)
    {e y : Route} (h : Bgp.importRoute c s e = .ok (some y)) :
    ∃ b nh, e.bgp = some b ∧ Bgp.AsPath.containsAs b.asPath s.localAs = false ∧
      e.nextHopIp? = some nh ∧ y = imported s e b nh := by
  unfold Bgp.importRoute at h
  cases hb : e.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some b =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs b.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : e.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp only [hn, hip, Option.bind_none, pure, Except.pure, bind, Except.bind,
          Except.ok.injEq, Option.some.injEq] at h
        exact ⟨b, nh, rfl, by simpa using hc, rfl, h.symm⟩

theorem import_some {c : Configuration} {s : Bgp.Session} (hip : s.localEnd.af.importPolicy = none)
    {e : Route} {b : BgpAttrs} {nh : Ip} (hb : e.bgp = some b)
    (hc : Bgp.AsPath.containsAs b.asPath s.localAs = false) (hn : e.nextHopIp? = some nh) :
    Bgp.importRoute c s e = .ok (some (imported s e b nh)) := by
  unfold Bgp.importRoute
  simp only [hb, hc, Bool.false_eq_true, ↓reduceIte, hn, hip, Option.bind_none, pure,
    Except.pure, bind, Except.bind]
  rfl

/-! ## What a router sends and what it selects among -/

theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hexp : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p hp =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [hgen] at hgens
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
    subst hgens
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [hadd, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
        Except.ok.injEq] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      subst hyr
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      simp only [hp] at hpairs
      obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
      simp only [hexp, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
      subst hpairs
      simp only [Array.append_empty] at hq
      obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := bind_ok hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r'' =>
          have hq' : r = x ∧ y = r'' := by simpa using hq
          rw [hq'.2]
          have hx := Array.mem_toList_iff.mp hx
          rw [hadd] at hx
          exact ⟨x, hx, ho⟩
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · simp at hy

/-- The routes a BGP process originates, by policy. -/
def origination (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {y : Route} (hy : y ∈ cands) :
    (∃ nm ∈ origination r.config p, ∃ pol, nm.1.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · left
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨(name, mech), hnm, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · rw [hann] at hannd
      simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hannd
      subst hannd; simp at hy
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · simp only [Array.toList_empty, Router.collect, pure, Except.pure,
        Except.ok.injEq] at hextl
      subst hextl; simp at hy
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

/-! ## AS paths -/

theorem len_cons (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append]
  omega

theorem contains_cons (a z : Nat) (p : AsPath) :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ p) z = (decide (z = a) || Bgp.AsPath.containsAs p z) := by
  simp [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single]

end FatTreeTrial
