import LeanBatfishLib

/-!
# One update spreads a route

Generic facts about one router's update, for the liveness half of the proof:

* `exports_mem'`: a router sends the export of a best path that is active in its main RIB or
  that it originated (`KeepOK`);
* `step_bgpBest_of_recv`: a router that imports a route for `d` whose next hop resolves
  selects a route for `d`;
* `step_main_admin0`: in a router without statics, generated routes, OSPF or IS-IS, and whose
  BGP routes have positive distances, the main-RIB routes of distance 0 are base routes, and the
  base routes of distance and metric 0 keep a route of their prefix there;
* `step_has_of_best`: a best path for `d` that is a routing route gives one that is active.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- Router `k` in state `x` sends route `r` if it is a best path: `r` is active in its main RIB,
or `k` exports from its BGP RIB and originated `r`. -/
def KeepOK (k : Router) (x : RouterState) (r : Route) : Prop :=
  (Rib.ofRoutes x.main).isActive r = true ∨
    (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self)

/-- Router `k` in state `x` has a best path for `d` that it sends. -/
def HasP (d : Prefix) (k : Router) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = d ∧ KeepOK k x r

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : KeepOK k ks r)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hact with hact | ⟨h1, h2⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- **Spreading.** If router `r` reads, over session `l`, a neighbor `k` that has a best path
for `d` it sends, whose export `r` imports with a next hop that resolves, then `r` selects a
best path for `d`. -/
theorem step_bgpBest_of_recv {net : Array Router} {r k : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} {d : Prefix} (h : r.step net X input = .ok st)
    {p : BgpProcess} (hp : r.bgp = some p)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) (hk : net[l.sender]? = some k) {pk : BgpProcess}
    (hkp : k.bgp = some pk) (hadd : l.session.reverse.additionalPaths = false)
    (hhas : HasP d k (X l.sender))
    (hsend : ∀ x ∈ (X l.sender).bgpBest, x.network = d → ∃ e z,
      Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧
      resolvedIn (Rib.ofRoutes (X r.index).main) z = true) :
    ∃ b ∈ st.bgpBest, b.network = d := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨x, hx, hxd, hkeep⟩ := hhas
  obtain ⟨e, z, he, hz, hres⟩ := hsend x hx hxd
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hex := exports_mem' hxs hkp hadd hx hkeep he
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex z hz hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
  have hst : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by rw [← hsel]
  refine ⟨b, hst ▸ hb, ?_⟩
  rw [hbn]
  have h1 : y.network = z.network := congrArg Prod.fst hyk
  rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hxd]

/-- What a simple router (no conditional statics, generated routes, OSPF or IS-IS) offers its
main RIB: its base routes and the routing routes its BGP RIB exposes. -/
def SimpleRouter (r : Router) : Prop :=
  r.conditionalStatics = #[] ∧ r.vrf.generatedRoutes = #[] ∧ r.ospf = none ∧ r.isis = none

theorem step_main_simple {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) (hs : SimpleRouter r) :
    st.main = mainRib (r.base ++ (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
      | none => #[]).filter (!·.nonRouting)) := by
  obtain ⟨hstat, hgen, hospf, hisis⟩ := hs
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, _, hstatS, hgensS, _, _, hmain⟩ :=
    step_parts h
  have h1 : stat = #[] := by
    unfold Router.activeStatics at hstatS
    rw [hstat] at hstatS
    simp [Router.collect, pure, Except.pure] at hstatS
    exact hstatS
  have h2 : gens = #[] := by
    unfold Router.generated at hgensS
    simp [hgen, pure, Except.pure] at hgensS
    exact hgensS
  have h3 : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospfS
    simp [hospf, pure, Except.pure] at hospfS
    rw [← hospfS]
  have h4 : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisisS
    simp [hisis, pure, Except.pure] at hisisS
    rw [← hisisS]
  rw [hmain, h1, h2, h3, h4]
  simp only [Array.append_empty]; rfl

/-- The BGP routes of a router have positive distances. -/
def BgpAdminPos (r : Router) : Prop :=
  r.config.keepsAdmin = true ∧ r.announcements = #[] ∧
    (∀ p, r.bgp = some p → p.aggregates = #[]) ∧
    (∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ r.bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

theorem step_main_admin0 {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) (hs : SimpleRouter r)
    (ha : BgpAdminPos r) {y : Route} (hy : y ∈ st.main) (hy0 : y.admin = 0) : y ∈ r.base := by
  rw [step_main_simple h hs] at hy
  have hy' := mem_mainRib hy
  have hnr : y.nonRouting = false := by
    unfold mainRib at hy
    have := (Array.mem_filter.mp (mem_bestBy hy)).2
    simpa using this
  rcases Array.mem_append.mp hy' with hb | he
  · exact hb
  · exfalso
    have he := (Array.mem_filter.mp he).1
    split at he
    · rename_i p hp
      obtain ⟨hka, hann, hagg, hext, hlink⟩ := ha
      obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
      obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
      have hyc : y ∈ cands := by
        apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X r.index).main)
          (old := (X r.index).bgp)
        rw [← hsel]
        exact mem_exposed he
      have := bgpCandidates_admin hc hka hann (hagg p hp) hext hlink y hyc hnr
      omega
    · simp at he

/-- A base route of distance and metric 0 keeps a base route of its prefix in the main RIB. -/
theorem step_main_base {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) (hs : SimpleRouter r)
    (ha : BgpAdminPos r) {C : Route} (hC : C ∈ r.base) (hC0 : C.admin = 0) (hCm : C.metric = 0)
    (hCnr : C.nonRouting = false) : ∃ y ∈ st.main, y.network = C.network ∧ y ∈ r.base := by
  have hm := step_main_simple h hs
  have hCin : C ∈ (r.base ++ (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
      | none => #[]).filter (!·.nonRouting)).filter (!·.nonRouting) :=
    Array.mem_filter.mpr ⟨Array.mem_append_left _ hC, by simp [hCnr]⟩
  obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hCin
  have hy' : y ∈ st.main := by rw [hm]; exact hy
  refine ⟨y, hy', hyn, step_main_admin0 h hs ha hy' ?_⟩
  simp only [Rib.morePreferred, Rib.mainPreference, hC0, hCm, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, Bool.and_eq_false_iff] at hpref
  omega

/-- A best path for `d` that is a routing route, in a simple router without multipath whose
base routes are not for `d`, gives a best path for `d` active in the main RIB. -/
theorem step_has_of_best {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) (hs : SimpleRouter r)
    {p : BgpProcess} (hp : r.bgp = some p) (hmp : (Bgp.ribSettings p).multipath = false)
    {d : Prefix} (hbase : ∀ y ∈ r.base, y.network ≠ d)
    {b : Route} (hb : b ∈ st.bgpBest) (hbd : b.network = d) (hbnr : b.nonRouting = false) :
    HasP d r st := by
  have hm := step_main_simple h hs
  rw [hp] at hm
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hm
  obtain ⟨y, hy, hyd⟩ := mainRib_nonempty (rs := r.base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbd, hbnr⟩
  have hyb : y ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy) with h1 | h1
    · exact absurd hyd (hbase y h1)
    · exact (Array.mem_filter.mp h1).1
  refine ⟨y, hyb, hyd, Or.inl ?_⟩
  rw [hm]
  exact isActive_mainRib hy

/-! ## Locally originated routes -/

theorem foldl_net {α : Type} (f : Array Route → α → Array Route) (g : α → Route)
    (hA : ∀ acc a, ∃ y ∈ f acc a, y.network = (g a).network)
    (hB : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) :
    ∀ (l : List α) (init : Array Route),
      (∀ a ∈ l, ∃ y ∈ l.foldl f init, y.network = (g a).network) ∧
      (∀ y ∈ init, ∃ y' ∈ l.foldl f init, y'.network = y.network) := by
  intro l
  induction l with
  | nil => intro init; exact ⟨fun a ha => (by cases ha), fun y hy => ⟨y, hy, rfl⟩⟩
  | cons a as ih =>
    intro init
    obtain ⟨ih1, ih2⟩ := ih (f init a)
    refine ⟨fun b hb => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨y, hy, hyn⟩ := hA init b
        obtain ⟨y', hy', hy'n⟩ := ih2 y hy
        exact ⟨y', hy', hy'n.trans hyn⟩
      · exact ih1 b hb
    · obtain ⟨y1, hy1, hy1n⟩ := hB init a y hy
      obtain ⟨y', hy', hy'n⟩ := ih2 y1 hy1
      exact ⟨y', hy', hy'n.trans hy1n⟩

/-- `localBest` keeps a route of the network of each route it is given. -/
theorem localBest_net (p : BgpProcess) (rs : Array Route) :
    ∀ x ∈ rs, ∃ y ∈ localBest p rs, y.network = x.network := by
  intro x hx
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_net _ id ?_ ?_ rs.toList #[]).1 x (Array.mem_toList_iff.mpr hx)
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = r.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
      split
      · refine ⟨r, ?_, rfl⟩
        rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
      · exact ⟨acc[i], Array.getElem_mem hlt, hnet⟩
  · intro acc r y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = r.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        rw [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          exact ⟨r, Array.mem_setIfInBounds hlt, hnet.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have hj' : j < (acc.setIfInBounds i r).size := by simpa using hj
          have := Array.getElem_mem hj'
          rw [Array.getElem_setIfInBounds hj, ite_eq_right_iff.mpr (fun h => absurd h hij)] at this
          exact this
      · exact ⟨y, hy, rfl⟩

/-- **Origination.** A router whose main RIB held `x`, which one of its origination policies
turns into `o`, selects a best path for the network of `o`. -/
theorem step_bgpBest_of_orig {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st)
    {p : BgpProcess} (hp : r.bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x o : Route} (hx : x ∈ (X r.index).main)
    (ho : Bgp.redistribute r.config p pol mech x = .ok (some o)) :
    ∃ b ∈ st.bgpBest, b.network = o.network := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hst : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by rw [← hsel]
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, _, hc⟩ := bind_ok hc
  obtain ⟨received, _, hc⟩ := bind_ok hc
  obtain ⟨external, _, hc⟩ := bind_ok hc
  obtain ⟨aggs, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hoz : o ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[o])
      (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
  have hoo : o ∈ originated := collect_mem horig hnm' hzs hoz
  obtain ⟨y, hy, hyn⟩ := localBest_net p originated o hoo
  obtain ⟨y', hy', hyk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable (Rib.ofRoutes (X r.index).main) nh
      | _ => true) ++ aggs) (x := y) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  subst hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy'
  refine ⟨b, hst ▸ hb, ?_⟩
  rw [hbn, ← hyn]
  exact congrArg Prod.fst hyk

/-! ## BGP routes have BGP protocols -/

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = learnedProto s := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp_all [learnedProto]; done))
  all_goals
    rename_i pol hpol _ o ho _
    subst h
    rw [process_protocol ho]

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  simp only [pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals
    rename_i o ho _
    subst h
    rw [process_protocol ho]
    rfl

/-- A BGP protocol. -/
abbrev BgpProto (y : Route) : Prop := y.protocol = .bgp ∨ y.protocol = .ibgp

theorem bgpCandidates_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, BgpProto y := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, _, e, _, hx⟩ | ⟨ys, hys, hy⟩
  · exact Or.inl (redistribute_protocol hx)
  · rw [hann] at ha; simp at ha
  · unfold BgpProto; rw [importRoute_protocol hx]; unfold learnedProto; split <;> simp
  · unfold BgpProto; rw [importRoute_protocol hx]; unfold learnedProto; split <;> simp
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

/-- After an update, the best paths have BGP protocols. -/
theorem step_bgpBest_protocol {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st)
    (hann : r.announcements = #[]) (hagg : ∀ p, r.bgp = some p → p.aggregates = #[]) :
    ∀ y ∈ st.bgpBest, BgpProto y := by
  intro y hy
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  cases hp : r.bgp with
  | none =>
    unfold Router.bgpStep at hbgp
    simp [hp, pure, Except.pure] at hbgp
    rw [hbgp.2] at hy; simp at hy
  | some p =>
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
    apply bgpCandidates_protocol hc hann (hagg p hp)
    apply mem_selectBgp (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X r.index).main)
      (old := (X r.index).bgp)
    right
    rw [← hsel]
    exact hy

end LeanBatfish.Model
