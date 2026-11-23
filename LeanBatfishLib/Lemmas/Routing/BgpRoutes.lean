import LeanBatfishLib.Lemmas.Routing.IsisRoutes

/-!
# How BGP routes move from router to router

What a router's update does with the routes it can learn:

* `exports_mem`: a router sends, over a session without add-path, the export of each of its
  best paths that is active in its main RIB;
* `bgpCandidates_mem`: the BGP RIB an update builds is the selection (`selectBgp`) among
  candidates (`Router.bgpCandidates`) that include, for each route it imports from a neighbor
  or a peer outside the network whose next hop resolves, a route from the same source;
* `bgpCandidates_admin`: the routing routes among the candidates have the distances of the
  sessions they came over, when no policy sets distances;
* `step_parts`: what a router's update is made of.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-! ## What a router sends -/

theorem mem_foldl_dedupPush {xs init : Array Route} {x : Route} (hx : x ∈ init) :
    x ∈ xs.foldl (fun acc y => if acc.contains y then acc else acc.push y) init := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing init with
  | nil => exact hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    apply ih
    split
    · exact hx
    · exact Array.mem_push_of_mem _ hx

/-- A router sends, over a session without add-path, the export of each best path active in
its main RIB. -/
theorem exports_mem {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## What a router selects -/

theorem collect_each {α β : Type} {xs : List α} {f : α → EvalM (Array β)} {ys : Array β}
    (h : Router.collect xs f = .ok ys) {x : α} (hx : x ∈ xs) : ∃ zs, f x = .ok zs := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    simp only [Router.collect, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i za hza
      split at h
      · cases h
      · rename_i ws hw
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨za, hza⟩
        · exact ih hw hx

/-- A learned route whose next hop `bgpStep` accepts: one that resolves in the main RIB
`main`. -/
def resolvedIn (main : Rib) (x : Route) : Bool :=
  match x.nextHop with
  | .ip nh => x.protocol == .aggregate || Bgp.resolvable main nh
  | _ => true

/-- **The candidates of the BGP RIB** include, for each route the router imports from a peer
outside the network or from a neighbor whose next hop resolves, a route from the same source.
(`Router.bgpStep_cands`: the BGP RIB is the selection among them.) -/
theorem bgpCandidates_mem {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands) :
      (∀ a ∈ input, ∀ e, r.externalPeers.find? (·.1 == a.1) = some e → ∀ z,
        Bgp.importRoute r.config e.2 a.2 = .ok (some z) → resolvedIn oldMain z = true →
        ∃ y ∈ cands, sourceKey y = sourceKey z) ∧
      (∀ l ∈ r.bgpLinks, ∀ k, net[l.sender]? = some k → ∀ xs,
        k.exports (X l.sender) l.session.reverse = .ok xs → ∀ x ∈ xs, ∀ z,
        Bgp.importRoute r.config l.session x = .ok (some z) → resolvedIn oldMain z = true →
        ∃ y ∈ cands, sourceKey y = sourceKey z) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, _, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  refine ⟨?_, ?_⟩
  · intro a ha e he z hz hres
    apply evictSameSource_source
    refine Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_filter.mpr ⟨?_, hres⟩))
    refine Array.mem_append_right _ (collect_mem hextl (x := a) (zs := #[z])
      (Array.mem_toList_iff.mpr ha) ?_ (by simp))
    obtain ⟨ip, x⟩ := a
    obtain ⟨ip', s⟩ := e
    simp only at he hz
    simp [he, hz, bind, Except.bind, pure, Except.pure]
  · intro l hl k hk xs hxs x hx z hz hres
    apply evictSameSource_source
    refine Array.mem_append_left _ (Array.mem_append_right _ (Array.mem_filter.mpr ⟨?_, hres⟩))
    refine Array.mem_append_left _ (Array.mem_append_right _ ?_)
    have hl' := Array.mem_toList_iff.mpr hl
    obtain ⟨zs, hzs⟩ := collect_each hrecv hl'
    refine collect_mem hrecv hl' hzs ?_
    simp only [hk, hxs, bind, Except.bind] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)

/-- The candidates are computed only when each neighbor's export succeeds. -/
theorem bgpCandidates_exports {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router} (hk : net[l.sender]? = some k) :
    ∃ xs, k.exports (X l.sender) l.session.reverse = .ok xs := by
  unfold Router.bgpCandidates at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hrecv, _⟩ := bind_ok h
  obtain ⟨zs, hzs⟩ := collect_each hrecv (Array.mem_toList_iff.mpr hl)
  simp only [hk, bind, Except.bind] at hzs
  split at hzs
  · cases hzs
  · exact ⟨_, ‹_›⟩

/-- **Where candidates come from**: a candidate of the BGP RIB is a main-RIB route
redistributed, an announcement, an import of what a neighbor sends, an import of what a peer
outside the network announces, or an aggregate. -/
theorem bgpCandidates_from {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ pol mech, ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some y)) ∨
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
    obtain ⟨⟨name, mech⟩, _, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol _
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨pol, mech, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

/-- BGP routes are never redistributed into BGP. -/
theorem redistribute_bgpRoute {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x : Route} (hx : x.isBgpRoute = true) :
    Bgp.redistribute c p pol mech x = .ok none := by
  unfold Bgp.redistribute
  simp [hx, pure, Except.pure]

/-! ## Administrative distances -/

/-- The protocol of a route learned over a session. -/
abbrev learnedProto (s : Bgp.Session) : RoutingProtocol := if s.isEbgp then .bgp else .ibgp

/-- A route imported over a session has the session's distance for its protocol, when no policy
of the configuration sets distances. -/
theorem importRoute_admin {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) (hc : c.keepsAdmin = true) :
    y.admin = Bgp.adminCost s.localEnd.process (learnedProto s) := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; simp_all [learnedProto]; done))
  all_goals
    rename_i pol hpol _ o ho _
    subst h
    obtain ⟨n, hn⟩ : ∃ n, s.localEnd.af.importPolicy = some n := by
      cases hn : s.localEnd.af.importPolicy with
      | none => rw [hn] at hpol; cases hpol
      | some n => exact ⟨n, rfl⟩
    rw [hn] at hpol
    have hk := Configuration.keepsAdmin_find hc (by simpa using hpol)
    rw [process_admin ho hc hk]
    try simp_all [learnedProto]

/-- A route redistributed into BGP is marked `nonRouting`. -/
theorem redistribute_nonRouting {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.nonRouting = true := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_nonRouting ho]
    · cases h

/-- The routing routes among a router's BGP candidates have at least distance `m`, when every
session's BGP distances are at least `m`, the router makes no announcements and no aggregates,
and no policy sets distances. -/
theorem bgpCandidates_admin {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hc : r.config.keepsAdmin = true) (hann : r.announcements = #[]) (hagg : p.aggregates = #[])
    {m : Nat} (hext : ∀ e ∈ r.externalPeers, m ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))
    (hlink : ∀ l ∈ r.bgpLinks, m ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) :
    ∀ y ∈ cands, y.nonRouting = false → m ≤ y.admin := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro y hy hnr
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · exfalso
    obtain ⟨⟨name, mech⟩, _, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hzs hy
      rw [redistribute_nonRouting (mem_ret_toArray hws hy)] at hnr
      cases hnr
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [hann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      split at hzs
      · obtain ⟨xs, _, hzs⟩ := bind_ok hzs
        obtain ⟨x, _, ws, hws, hy⟩ := mem_collect hzs hy
        rw [importRoute_admin (mem_ret_toArray hws hy) hc]
        exact hlink l hl
      · simp [throw, throwThe, MonadExceptOf.throw] at hzs
    · obtain ⟨⟨ip, x⟩, _, zs, hzs, hy⟩ := mem_collect hextl hy
      simp only [] at hzs
      split at hzs
      · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
      · rename_i ip' s he'
        rw [importRoute_admin (mem_ret_toArray hzs hy) hc]
        exact hext (ip', s) (Array.mem_of_find?_eq_some he')
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

/-! ## A router's update -/

set_option maxHeartbeats 2000000 in
/-- What a router's update is made of. -/
theorem step_parts {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) :
    ∃ ospfRes isisRes stat gens, r.ospfStep X (X r.index) = .ok ospfRes ∧
      r.isisStep net X (X r.index) = .ok isisRes ∧
      r.bgpStep net X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok (st.bgp, st.bgpBest) ∧
      r.activeStatics (Rib.ofRoutes (X r.index).main) = .ok stat ∧
      r.generated (X r.index).main = .ok gens ∧
      st.isisL1 = isisRes.1 ∧ st.isisL2 = isisRes.2.1 ∧
      st.main = mainRib (r.base ++ stat ++ gens ++ ospfRes.2.2.2.2 ++ isisRes.2.2 ++
        (match r.bgp with
          | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
          | none => #[]).filter (!·.nonRouting)) := by
  unfold Router.step at h
  obtain ⟨⟨oi, oe, e1, e2, om⟩, hospf, h⟩ := bind_ok h
  simp only [] at h
  obtain ⟨⟨i1, i2, im⟩, hisis, h⟩ := bind_ok h
  simp only [] at h
  obtain ⟨⟨kept, best⟩, hbgp, h⟩ := bind_ok h
  simp only [] at h
  obtain ⟨stat, hstat, h⟩ := bind_ok h
  obtain ⟨gens, hgens, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨_, _, stat, gens, hospf, hisis, hbgp, hstat, hgens, rfl, rfl, rfl⟩

/-- With the block checks, the only routes in the block a router offers its main RIB are those
its BGP RIB exposes, when its base routes are outside the block. -/
theorem step_main_block {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hbase : r.base.all (outsideB block ·.network) = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    ∃ others, Every (fun y => ¬ InBlock block y) others ∧
      st.main = mainRib (others ++ (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, _⟩ := hc
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, _, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  have ho := ospfStep_block hospfStep (every_outside_of_all hol) hospfc hold
    (fun l hl => ⟨_, hospf l hl⟩)
  have hi := isisStep_block hisisStep (every_outside_of_all hi1) (every_outside_of_all hi2)
    hisisc hold (fun l hl => ⟨_, hisis l hl⟩)
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  refine ⟨_, ?_, hmain⟩
  have := every_outside_of_all hbase
  have := ho.2.2.2.2
  have := hi.2.2
  every

end LeanBatfish.Model
