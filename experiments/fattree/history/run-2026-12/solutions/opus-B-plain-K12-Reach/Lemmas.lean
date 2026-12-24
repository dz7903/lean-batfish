import LeanBatfishLib

open LeanBatfish LeanBatfish.Model

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.K12.Proof

/-- The export policy that Batfish generates for a Cisco neighbor without a route map. -/
def peerExport (name cname : String) : RoutingPolicy :=
  ⟨name, #[.ifThen (.call cname) #[.static .exitAccept] #[.static .exitReject]]⟩

theorem exec_static (n : Nat) (t : StaticStatementType) :
    Policy.exec (n + 1) (.static t) = Policy.staticStatement t := Policy.exec.eq_2 n t

theorem process_peerExport {ctx : Policy.Context} {name cname : String} {cp : RoutingPolicy}
    (hc : ctx.config.routingPolicies.find? cname = some cp)
    (hcp : cp.statements = #[.static .returnTrue]) (pre : Route) :
    Policy.process ctx (peerExport name cname) pre = .ok { accepted := true, output := pre } := by
  obtain ⟨cn, cs⟩ := cp
  simp only at hcp
  subst hcp
  rw [Policy.process, show policyFuel = Nat.succ 255 from rfl, Policy.callPolicy.eq_2]
  simp only [peerExport, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  rw [show (255 : Nat) = Nat.succ 254 from rfl, Policy.exec.eq_3,
    show (254 : Nat) = Nat.succ 253 from rfl, show (253 : Nat) = Nat.succ 252 from rfl,
    show (252 : Nat) = Nat.succ 251 from rfl]
  simp only [Policy.eval.eq_3, Policy.execAll.eq_2, Policy.callPolicy.eq_2, Policy.exec.eq_2, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  simp [exec_static, liftM, monadLift, MonadLift.monadLift, StateT.lift, ReaderT.run, Policy.lookupPolicy, hc, Policy.staticStatement, ReaderT.run, StateT.run,
    bind, pure, ReaderT.bind, StateT.bind, Except.bind, ReaderT.pure, StateT.pure, Except.pure,
    get, getThe, MonadStateOf.get, StateT.get, read, readThe, MonadReaderOf.read, ReaderT.read,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

end FatTree.Plain.K12.Proof

namespace FatTree.Plain.K12.Proof

open LeanBatfish.Reasoning LeanBatfish.Policy

/-- Exporting over a session whose export policy is `peerExport`: pre-export, then post-export. -/
theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} {r : Route} {name cname : String}
    {cp : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some (peerExport name cname))
    (hc : c.routingPolicies.find? cname = some cp) (hcp : cp.statements = #[.static .returnTrue]) :
    Bgp.exportRoute c s r = .ok ((Bgp.preExport s r).map (Bgp.postExport s r.nextHopIp?)) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => simp [pure, Except.pure]
  | some pre =>
    have := process_peerExport (ctx := Bgp.policyContext c s .out r) (name := name) hc hcp pre
    simp [hpol, this, bind, Except.bind, pure, Except.pure]

/-- What an eBGP session without communities makes of a route it exports. -/
structure Exported (s : Bgp.Session) (r e : Route) : Prop where
  hasBgp : r.bgp.isSome = true
  eBgp : e.bgp.isSome = true
  asPath : e.asPath = #[AsSet.single s.localAs] ++ r.asPath
  weight : (e.bgp.getD {}).weight = 0
  lp : (e.bgp.getD {}).localPreference = 100
  comms : e.communities = {}
  generated : e.generated = r.generated
  network : e.network = r.network
  nextHop : e.nextHop = .ip s.localIp
  protocol : e.protocol = .bgp

theorem exported_of_post {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre)
    (he : s.isEbgp = true) (hc1 : s.localEnd.af.capabilities.sendCommunity = false)
    (hc2 : s.localEnd.af.capabilities.sendExtendedCommunity = false) :
    Exported s r (Bgp.postExport s r.nextHopIp? pre) := by
  unfold Bgp.preExport at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨attrs, hattrs, _, _, _, _, _, _, _, _, _, _, cl, hcl, h⟩ := h
  subst h
  constructor <;> simp [Bgp.postExport, he, hc1, hc2, Bgp.dropNonTransitive, CommunitySet.filter,
      Route.nextHopIp?, BgpAttrs.defaultLocalPreference, Route.asPath, Route.communities, hattrs] <;> rfl

/-- The export of a route with BGP attributes and without the communities that stop it. -/
theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hr : r.bgp = some attrs)
    (he : s.isEbgp = true) (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hc : attrs.communities = {}) : ∃ pre, Bgp.preExport s r = some pre := by
  unfold Bgp.preExport Bgp.preExport.reflectedClusterList
  simp [hr, he, hm, hc, Bgp.allowAsPathOut, CommunitySet.contains, guard, failure, pure]

/-- What importing over an eBGP session without an import policy makes of a route. -/
structure Imported (s : Bgp.Session) (x y : Route) : Prop where
  noLoop : Bgp.AsPath.containsAs x.asPath s.localAs = false
  eBgp : y.bgp.isSome = true
  asPath : y.asPath = x.asPath
  weight : (y.bgp.getD {}).weight = (x.bgp.getD {}).weight
  lp : (y.bgp.getD {}).localPreference = (x.bgp.getD {}).localPreference
  comms : y.communities = x.communities
  generated : y.generated = x.generated
  network : y.network = x.network
  nextHop : y.nextHopIp? = x.nextHopIp?
  protocol : y.protocol = .bgp
  from_ : y.bgp.map (·.receivedFrom) = some (.ip s.remoteIp)
  local_ : (y.bgp.getD {}).isTrackableLocal = false

theorem importRoute_spec {c : Configuration} {s : Bgp.Session} {x y : Route}
    (he : s.isEbgp = true)
    (hpol : s.localEnd.af.importPolicy = none) (h : Bgp.importRoute c s x = .ok (some y)) :
    Imported s x y := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nh =>
        simp [hn, hpol, he, pure, Except.pure, bind, Except.bind] at h
        subst h
        constructor <;> simp_all [Route.asPath, Route.communities, Route.nextHopIp?,
          BgpAttrs.isTrackableLocal]

theorem importRoute_some {c : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs}
    {nh : Ip} (hpol : s.localEnd.af.importPolicy = none) (hx : x.bgp = some attrs)
    (hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hn : x.nextHopIp? = some nh) :
    ∃ y, Bgp.importRoute c s x = .ok (some y) := by
  unfold Bgp.importRoute
  simp [hx, hc, hn, hpol, pure, Except.pure, bind, Except.bind]


/-! ## What a router sends -/

/-- Every route a Cisco-style router sends, over a session without add-path and without routes
generated for the neighbor, is the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hrib : k.config.exportBgpFromBgpRib = true)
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
    rw [hgen] at hgens
    simp [Router.collect, pure, Except.pure] at hgens
    subst hgens
    simp only [List.foldl_nil, Array.foldl_empty] at hy
    obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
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
      obtain ⟨fromRib, hrib', hpairs⟩ := bind_ok hpairs
      simp [hrib, bind, Except.bind, pure, Except.pure] at hpairs
      subst hpairs
      obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib' hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := bind_ok hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r'' =>
          have hq' : r = x ∧ r' = r'' := by simpa using hq
          have hx := Array.mem_toList_iff.mp hx
          simp only [hadd, Bool.false_eq_true, ↓reduceIte] at hx
          exact ⟨x, hx, by rw [hyr, hq'.2]; exact ho⟩
      · simp [pure, Except.pure] at hws; subst hws; simp at hq

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hinact : s.advertiseInactive = true) {r : Route}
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
    · simp [hinact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Locally originated routes -/

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    -- the step keeps a route of each network it had, and one of `a`'s network
    have hstep : ∀ z, (z = a ∨ z ∈ acc) → ∃ y ∈ (match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
        | none => acc.push a
        | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
            then acc.set! i a else acc), y.network = z.network := by
      intro z hz
      split
      · rcases hz with rfl | hz
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hz with rfl | hz
          · refine ⟨z, ?_, rfl⟩
            simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
            rw [Array.mem_iff_getElem]
            exact ⟨i, by simpa using hlt, by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hpi.1.symm⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              rw [Array.mem_iff_getElem]
              exact ⟨i, by simpa using hlt, by simp⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              rw [Array.mem_iff_getElem]
              exact ⟨j, by simpa using hj, by simp [Array.getElem_set, hij]⟩
        · rcases hz with rfl | hz
          · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
          · exact ⟨z, hz, rfl⟩
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hstep x (Or.inl rfl)))
      · exact ih _ (Or.inl h)
    · obtain ⟨y2, hy2, hy2n⟩ := hstep y (Or.inr hy)
      exact ih _ (Or.inr ⟨y2, hy2, hy2n.trans hyx⟩)


/-! ## Where candidates come from -/

/-- `bgpCandidates_from`, with the redistribution policy a redistributed route went through. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) (hind : p.independentNetworkPolicy = none)
    {y : Route} (hy : y ∈ cands) :
    (∃ pol, p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) ∨
    (∃ a ∈ r.announcements, Bgp.announcementRoute r.config p a = .ok (some y)) ∨
    (∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
      k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute r.config l.session x = .ok (some y)) ∨
    (∃ a ∈ input, ∃ e, r.externalPeers.find? (·.1 == a.1) = some e ∧
      Bgp.importRoute r.config e.2 a.2 = .ok (some y)) ∨
    (∃ ys, Bgp.aggregateRoutes r.config p
      (if r.config.generateBgpAggregatesFromMainRib then old.main
        else exposed (Bgp.ribSettings p) old.bgp old.bgpBest) oldMain = .ok ys ∧ y ∈ ys) := by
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
    simp only [hrib, ↓reduceIte, hind, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hnm
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
      · simp at hpol
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, zs, hzs, hy⟩ := mem_collect hannd hy
      exact Or.inr (Or.inl ⟨a, Array.mem_toList_iff.mp ha, mem_ret_toArray hzs hy⟩)
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · rename_i k hk
        obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        exact Or.inr (Or.inr (Or.inl ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx,
          mem_ret_toArray hws hy⟩))
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, ha, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(ip, x), Array.mem_toList_iff.mp ha, (ip', s), he',
          mem_ret_toArray hzs hy⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨aggs, haggs, hy⟩)))

end FatTree.Plain.K12.Proof
