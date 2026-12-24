import experiments.fattree.runs.trial.PathFrame
import experiments.fattree.runs.trial.StdPolicy

/-!
# Generic facts about export, import and the update, for routers without route maps
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem preExport_spec {s : Bgp.Session} {r pre : Route} (h : Bgp.preExport s r = some pre) :
    pre.asPath = r.asPath ∧ pre.nextHop = .discard ∧
    pre.protocol = (if s.isEbgp then .bgp else .ibgp) ∧ r.bgp.isSome := by
  unfold Bgp.preExport at h
  cases hb : r.bgp with
  | none => simp [hb, bind, Option.bind] at h
  | some attrs =>
    simp only [hb, bind, Option.bind] at h
    repeat' split at h
    all_goals (try simp_all)
    all_goals (subst h; simp_all [Route.asPath])

theorem export_spec {c : Configuration} {s : Bgp.Session} {r x : Route}
    (h : Bgp.exportRoute c s r = .ok (some x)) (hc : c.keepsPath = true) (he : s.isEbgp = true)
    (hsc : s.localEnd.af.capabilities.sendCommunity = false)
    (hse : s.localEnd.af.capabilities.sendExtendedCommunity = false) :
    x.network = r.network ∧ x.asPath = #[AsSet.single s.localAs] ++ r.asPath ∧ x.bgp.isSome ∧
    (x.bgp.getD {}).weight = 0 ∧
    (x.bgp.getD {}).localPreference = BgpAttrs.defaultLocalPreference ∧
    x.protocol = .bgp ∧ x.nextHop = .ip s.localIp ∧
    (x.bgp.getD {}).communities = Bgp.dropNonTransitive {} := by
  have hnet := (exportRoute_network h).1
  unfold Bgp.exportRoute at h
  cases hpre : Bgp.preExport s r with
  | none => simp [hpre, pure, Except.pure] at h
  | some pre =>
    simp only [hpre] at h
    obtain ⟨hpa, hpn, hpp, _⟩ := preExport_spec hpre
    cases hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy with
    | none => simp [hpol, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | some pol =>
      simp only [hpol, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i o ho
        split at h
        · simp [pure, Except.pure] at h
        · simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          have hkp := process_asPath ho (by simpa [Bgp.policyContext] using hc)
            (Configuration.keepsPath_find hc hpol)
          have hpr := process_protocol ho
          obtain ⟨hap, hnh⟩ := Prod.mk.inj hkp
          refine ⟨hnet, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hpa, ← hap]
            unfold Bgp.postExport
            cases hb : o.output.bgp <;> simp [Route.asPath, hb, he]
          · simp [Bgp.postExport]
          · simp [Bgp.postExport]
          · simp [Bgp.postExport, he]
          · simp only [Bgp.postExport]
            rw [hpr, hpp]
            simp [he]
          · simp only [Bgp.postExport, Route.nextHopIp?, hnh, hpn, he]
            rfl
          · simp [Bgp.postExport, he, hsc, hse]

theorem import_spec {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) (hp : s.localEnd.af.importPolicy = none)
    (he : s.isEbgp = true) :
    y.network = x.network ∧ y.asPath = x.asPath ∧ Bgp.AsPath.containsAs x.asPath s.localAs = false ∧
    y.bgp.isSome ∧ (y.bgp.getD {}).weight = (x.bgp.getD {}).weight ∧
    (y.bgp.getD {}).localPreference = (x.bgp.getD {}).localPreference ∧
    (y.bgp.getD {}).communities = (x.bgp.getD {}).communities ∧
    y.protocol = .bgp ∧ (y.bgp.getD {}).originMechanism = .learned ∧
    (y.bgp.getD {}).receivedFrom = .ip s.remoteIp ∧
    (y.bgp.getD {}).pathId = (x.bgp.getD {}).pathId ∧
    ∃ ip, x.nextHopIp? = some ip ∧ y.nextHop = .ip ip := by
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    by_cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = true
    · simp [hc, pure, Except.pure] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hip : x.nextHopIp? with
      | none => simp [hip, throw, throwThe, MonadExceptOf.throw] at h
      | some ip =>
        simp only [hip, hp, Option.bind_none, pure, Except.pure, Except.ok.injEq,
          Option.some.injEq] at h
        subst h
        simp_all [Route.asPath]

theorem import_some {c : Configuration} {s : Bgp.Session} {x : Route} {attrs : BgpAttrs} {ip : Ip}
    (hp : s.localEnd.af.importPolicy = none) (hb : x.bgp = some attrs)
    (hc : Bgp.AsPath.containsAs attrs.asPath s.localAs = false) (hip : x.nextHopIp? = some ip) :
    ∃ y, Bgp.importRoute c s x = .ok (some y) := by
  unfold Bgp.importRoute
  simp [hb, hc, hip, hp, pure, Except.pure]


theorem export_some {c : Configuration} {s : Bgp.Session} {r : Route} {attrs : BgpAttrs}
    {pol cp : RoutingPolicy} {common : String}
    (hb : r.bgp = some attrs) (he : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false)
    (hproto : r.protocol ≠ .ibgp)
    (hpol : c.routingPolicies.find? s.localEnd.af.exportPolicy = some pol)
    (hstd : StdExport pol common) (hcf : c.routingPolicies.find? common = some cp)
    (hcp : cp.statements = #[.static .returnTrue]) :
    ∃ x, Bgp.exportRoute c s r = .ok (some x) := by
  have hpre : ∃ pre, Bgp.preExport s r = some pre := by
    unfold Bgp.preExport Bgp.preExport.reflectedClusterList
    simp [hb, he, hmode, hna, hne, Bgp.allowAsPathOut, bind, Option.bind, guard, hproto, pure]
  obtain ⟨pre, hpre⟩ := hpre
  obtain ⟨o, ho, hacc⟩ := process_std (ctx := Bgp.policyContext c s .out r) (out := pre) hstd
    (by simpa [Bgp.policyContext] using hcf) hcp
  unfold Bgp.exportRoute
  simp [hpre, hpol, ho, hacc, bind, Except.bind, pure, Except.pure]

/-- What a router sends over a session without add-path: exports of its best paths, when it
exports from its BGP RIB and generates no routes for the neighbor. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hrib : k.config.exportBgpFromBgpRib = true)
    (hgen : s.localEnd.peer.generatedRoutes = #[]) {x : Route} (hxm : x ∈ xs) :
    ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some x) := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, hgens, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  have hg : gens = #[] := by
    rw [hgen] at hgens
    simp [Router.collect, pure, Except.pure] at hgens
    exact hgens
  subst hg
  have hxs : x ∈ sent := by simpa using hxm
  obtain ⟨⟨r, r'⟩, hpr, zs, hzs, hxz⟩ := mem_collect hsent hxs
  simp only [hap, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hzs
  subst hzs
  simp only [List.mem_toArray, List.mem_singleton] at hxz
  subst hxz
  unfold Router.exportPairs at hpairs
  simp only [hp, hrib] at hpairs
  obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
  simp only [↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
  subst hpairs
  have hpr' : (r, x) ∈ fromRib := by simpa [Router.collect] using Array.mem_toList_iff.mp hpr
  obtain ⟨r0, hr0, ws, hws, hw⟩ := mem_collect hfrom hpr'
  simp only [hap, Bool.false_eq_true, ↓reduceIte] at hr0
  split at hws
  · obtain ⟨e, he, hws⟩ := bind_ok hws
    simp only [pure, Except.pure, Except.ok.injEq] at hws
    subst hws
    cases e with
    | none => simp at hw
    | some e =>
      simp only [Option.map_some, Option.toArray_some, List.mem_toArray, List.mem_singleton,
        Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨_, Array.mem_toList_iff.mp hr0, he⟩
  · simp [pure, Except.pure] at hws; subst hws; simp at hw

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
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
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem set!_network {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, (hi hj).symm⟩
    simp only [Array.set!, Array.setIfInBounds, hj, ↓reduceDIte]
    have := Array.getElem_mem (xs := acc.set i r hj) (i := i) (by simpa using hj)
    simpa using this
  · refine ⟨acc[j], ?_, rfl⟩
    have : (acc.set! i acc[j] ≠ acc.set! i r) ∨ True := Or.inr trivial
    simp only [Array.set!, Array.setIfInBounds]
    split
    · rename_i hi'
      have hj' : j < (acc.set i r hi').size := by simpa using hj
      have := Array.getElem_mem hj'
      rwa [Array.getElem_set_ne _ _ (by omega)] at this
    · exact Array.getElem_mem hj

def localStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localStep_keeps (p : BgpProcess) (acc : Array Route) (a : Route) :
    (∀ y ∈ acc, ∃ y' ∈ localStep p acc a, y'.network = y.network) ∧
    ∃ y' ∈ localStep p acc a, y'.network = a.network := by
  unfold localStep
  dsimp only
  refine ⟨fun y hy => ?_, ?_⟩
  · split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      split
      · refine set!_network (fun h => ?_) hy
        obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1
      · exact ⟨y, hy, rfl⟩
  · split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · refine ⟨a, ?_, rfl⟩
        simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
        have := Array.getElem_mem (xs := acc.set i a hlt) (i := i) (by simpa using hlt)
        simpa using this
      · exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩

/-- Locally originated routes keep a route for every network they are offered. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  show ∃ y ∈ rs.foldl (localStep p) #[], y.network = x.network
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (localStep p) acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (localStep_keeps p acc x).2)
      · exact ih _ (Or.inl h)
    · obtain ⟨y', hy', hn⟩ := (localStep_keeps p acc a).1 y hy
      exact ih _ (Or.inr ⟨y', hy', hn.trans hyx⟩)

/-- The main RIB keeps a routing route of distance and metric 0. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false) (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end LeanBatfish.Model
