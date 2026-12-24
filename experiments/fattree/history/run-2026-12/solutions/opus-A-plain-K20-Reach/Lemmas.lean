import LeanBatfishLib
import experiments.fattree.runs.trial.PolicyLemma

/-!
# Generic facts: exports, imports and candidates of the BGP RIB
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Reasoning

/-! ## Export and import over the fabric's sessions -/

theorem exportRoute_eq {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hsh : exportShape c pol = true) (r : Route) :
    Bgp.exportRoute c s r = match Bgp.preExport s r with
      | none => .ok none
      | some pre => .ok (some (Bgp.postExport s r.nextHopIp? pre)) := by
  unfold Bgp.exportRoute
  cases hpre : Bgp.preExport s r with
  | none => rfl
  | some pre =>
    simp only [hpol, bind, Except.bind]
    rw [process_exportShape (ctx := Bgp.policyContext c s .out r) hsh]
    rfl

theorem preExport_some {s : Bgp.Session} {r : Route} {a : BgpAttrs} (hr : r.bgp = some a)
    (hc : a.communities = {}) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre := by
  simp [Bgp.preExport, hr, hc, he, hm, Bgp.preExport.reflectedClusterList, Bgp.allowAsPathOut,
    CommunitySet.contains, guard]

theorem preExport_some_inv {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre)
    (he : s.isEbgp = true) :
    ∃ a, r.bgp = some a ∧ pre.bgp.map (·.asPath) = some a.asPath ∧
      pre.nextHop = .discard ∧ pre.protocol = .bgp ∧ pre.network = r.network ∧
      pre.generated = r.generated := by
  unfold Bgp.preExport at h
  cases hr : r.bgp with
  | none => simp [hr] at h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    simp only [hr, he] at h
    simp [Option.bind, guard, failure] at h
    repeat' split at h
    all_goals (try cases h)
    all_goals simp_all

/-- What a route exported over an eBGP session of the fabric looks like. -/
theorem export_fields {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hsh : exportShape c pol = true) (he : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = false)
    (hse : s.localEnd.af.capabilities.sendExtendedCommunity = false)
    {r x : Route} (h : Bgp.exportRoute c s r = .ok (some x)) :
    ∃ a, r.bgp = some a ∧ x.network = r.network ∧ x.generated = r.generated ∧
      x.nextHop = .ip s.localIp ∧ x.protocol = .bgp ∧ ∃ b, x.bgp = some b ∧
      b.asPath = #[AsSet.single s.localAs] ++ a.asPath ∧ b.communities = {} ∧ b.weight = 0 ∧
      b.localPreference = 100 := by
  rw [exportRoute_eq hpol hsh] at h
  split at h
  · cases h
  · rename_i pre hpre
    simp only [Except.ok.injEq, Option.some.injEq] at h
    subst h
    obtain ⟨a, ha, hpath, hnh, hproto, hnet, hgen⟩ := preExport_some_inv hpre he
    refine ⟨a, ha, ?_⟩
    have hnh' : pre.nextHopIp? = none := by simp [Route.nextHopIp?, hnh]
    cases hb : pre.bgp with
    | none => simp [hb] at hpath
    | some pb =>
      simp only [hb, Option.map_some, Option.some.injEq] at hpath
      simp [Bgp.postExport, hnh', he, hsc, hse, hproto, hnet, hgen, hb, hpath,
        Bgp.dropNonTransitive, CommunitySet.filter, BgpAttrs.defaultLocalPreference]

theorem export_some {c : Configuration} {s : Bgp.Session} {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hsh : exportShape c pol = true) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    {r : Route} {a : BgpAttrs} (hr : r.bgp = some a) (hc : a.communities = {}) :
    ∃ x, Bgp.exportRoute c s r = .ok (some x) := by
  obtain ⟨pre, hpre⟩ := preExport_some hr hc he hm
  rw [exportRoute_eq hpol hsh, hpre]
  exact ⟨_, rfl⟩

/-- What a route imported without import policy looks like. -/
theorem import_fields {c : Configuration} {s : Bgp.Session}
    (hip : s.localEnd.af.importPolicy = none) {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) :
    ∃ b, x.bgp = some b ∧ Bgp.AsPath.containsAs b.asPath s.localAs = false ∧
      y.network = x.network ∧ y.generated = x.generated ∧ y.nonRouting = x.nonRouting ∧
      y.protocol = (if s.isEbgp then .bgp else .ibgp) ∧
      (∃ nh, x.nextHopIp? = some nh ∧ y.nextHop = .ip nh) ∧
      ∃ b', y.bgp = some b' ∧ b'.asPath = b.asPath ∧ b'.communities = b.communities ∧
        b'.weight = b.weight ∧ b'.localPreference = b.localPreference ∧
        b'.receivedFrom = .ip s.remoteIp := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some b =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs b.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · cases hn : x.nextHopIp? with
      | none => simp [hc, hn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      | some nh =>
        simp [hc, hn, hip, pure, Except.pure, bind, Except.bind] at h
        subst h
        refine ⟨b, rfl, by simpa using hc, rfl, rfl, rfl, rfl, ⟨nh, rfl, rfl⟩, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem import_some {c : Configuration} {s : Bgp.Session}
    (hip : s.localEnd.af.importPolicy = none) {x : Route} {b : BgpAttrs} (hb : x.bgp = some b)
    (hc : Bgp.AsPath.containsAs b.asPath s.localAs = false) {nh : Ip} (hn : x.nextHopIp? = some nh) :
    ∃ y, Bgp.importRoute c s x = .ok (some y) := by
  unfold Bgp.importRoute
  simp [hb, hc, hn, hip, pure, Except.pure, bind, Except.bind]

/-! ## What routers send -/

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

/-- What a router sends comes from its best paths, when it exports from its BGP RIB, without
add-path or routes generated for the neighbor. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false)
    (hrib : k.config.exportBgpFromBgpRib = true)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) {y : Route} (hy : y ∈ ys) :
    ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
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
        obtain ⟨fromRib, hrib', hpairs⟩ := bind_ok hpairs
        simp only [hrib, ite_true] at hpairs
        simp [pure, Except.pure, bind, Except.bind] at hpairs
        subst hpairs
        try simp only [Array.append_empty] at hq
        obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib' hq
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
      rw [hgen] at hg
      simp at hg

/-! ## The candidates of the BGP RIB -/

/-- **Where candidates come from**, keeping track of the redistribution policies. -/
theorem cands_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech pol, (name = p.redistributionPolicy ∨ name = p.independentNetworkPolicy) ∧
      (mech = OriginMechanism.redistribute ∨ mech = .network) ∧
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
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
    have hnm' : (name = p.redistributionPolicy ∨ name = p.independentNetworkPolicy) ∧
        (mech = OriginMechanism.redistribute ∨ mech = .network) := by
      split at hnm <;> simp at hnm <;> rcases hnm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, pol, hnm'.1, hnm'.2, hpol, x, Array.mem_toList_iff.mp hx,
        mem_ret_toArray hws hy⟩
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

/-- Replacing an element by one of the same network keeps the networks of an array. -/
theorem net_setIfInBounds {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hr : acc[i].network = r.network) {N : Prefix} (h : ∃ y ∈ acc, y.network = N) :
    ∃ y ∈ acc.setIfInBounds i r, y.network = N := by
  obtain ⟨y, hy, hyN⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hi, hr ▸ hyN⟩
  · refine ⟨acc[j], ?_, hyN⟩
    rw [Array.mem_iff_getElem]
    refine ⟨j, by simpa using hj, ?_⟩
    rw [Array.getElem_setIfInBounds hj]
    simp [hij]

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  generalize hN : x.network = N
  have hstep : ∀ (acc : Array Route) (r : Route), ((∃ y ∈ acc, y.network = N) ∨ r.network = N) →
      ∃ y ∈ (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc), y.network = N := by
    intro acc r h
    simp only []
    split
    · rcases h with ⟨y, hy, hyN⟩ | hr
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyN⟩
      · exact ⟨r, Array.mem_push_self, hr⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hget : acc[i]! = acc[i] := by simp [hlt]
      have h' : ∃ y ∈ acc, y.network = N := by
        rcases h with h | hr
        · exact h
        · exact ⟨acc[i], Array.getElem_mem hlt, hp.1.trans hr⟩
      split
      · simp only [Array.set!_eq_setIfInBounds]
        exact net_setIfInBounds hlt hp.1 h'
      · exact h'
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), ((∃ y ∈ acc, y.network = N) ∨ ∃ z ∈ l, z.network = N) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = N by
    exact this _ _ (Or.inr ⟨x, hx, hN⟩)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | ⟨z, hz, _⟩
    · exact h
    · cases hz
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzN⟩
    · exact Or.inl (hstep acc a (Or.inl h))
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl (hstep acc z (Or.inr hzN))
      · exact Or.inr ⟨z, hz, hzN⟩

/-- A route the router redistributes gives a candidate of its network. -/
theorem cands_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hrib : r.config.exportBgpFromBgpRib = true) {pol : RoutingPolicy}
    (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x0 : Route} (hx0 : x0 ∈ old.main) {y0 : Route}
    (hy0 : Bgp.redistribute r.config p pol .redistribute x0 = .ok (some y0)) :
    ∃ c ∈ cands, c.network = y0.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : y0 ∈ originated := by
    simp only [hrib, ite_true] at horig
    obtain ⟨zs, hz⟩ := collect_each horig (List.mem_cons_self ..)
    simp only [hpol] at hz
    refine collect_mem horig (List.mem_cons_self ..) (zs := zs) (by simp only [hpol]; exact hz) ?_
    exact collect_mem hz (Array.mem_toList_iff.mpr hx0) (zs := #[y0])
      (by simp [hy0, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hmem
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨c, hc, (congrArg Prod.fst hck).trans hy1n⟩

end FatTree.Plain.K20.Proof
