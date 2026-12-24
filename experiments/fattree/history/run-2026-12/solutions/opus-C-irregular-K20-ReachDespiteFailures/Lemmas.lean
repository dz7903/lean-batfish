import LeanBatfishLib

/-!
# Facts about one router's update used by the CB-graph

General facts about the definitions (no network in particular): a route of the best
preference stays in the main RIB, originated routes reach the BGP candidates, and a router
sends its own originated best paths.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- A routing route with distance and metric 0 stays in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (hadm : s.admin = 0) (hmet : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, hadm, hmet]

theorem foldl_has {α : Type} (f : α → Route → α) (mem : Route → α → Prop)
    (hstep : ∀ acc r, (∀ y, mem y acc → mem y (f acc r)) ∧ mem r (f acc r)) :
    ∀ (l : List Route) (init : α) (x : Route), x ∈ l → mem x (l.foldl f init) := by
  have keep : ∀ (l : List Route) (init : α) (y : Route), mem y init → mem y (l.foldl f init) := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons a as ih => intro init y h; exact ih _ _ ((hstep init a).1 y h)
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons a as ih =>
    intro init x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact keep as _ _ (hstep init x).2
    · exact ih _ x hx

/-- `localBest` keeps a route of every network it is given one of. -/
theorem localBest_has (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_has _ (fun (x : Route) (acc : Array Route) => ∃ y ∈ acc, y.network = x.network) ?_ rs.toList #[] x
    (Array.mem_toList_iff.mpr hx)
  intro acc r
  dsimp only
  split
  · exact ⟨fun y ⟨z, hz, hzn⟩ => ⟨z, Array.mem_push_of_mem _ hz, hzn⟩,
      ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
    obtain ⟨hlt, hpred, -⟩ := hi'
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hnet : acc[i].network = r.network := hpred.1
    split
    · -- `r` replaces `acc[i]`
      refine ⟨fun y ⟨z, hz, hzn⟩ => ?_, ⟨r, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hji : j = i
        · subst hji
          refine ⟨r, ?_, by rw [← hzn, hnet]⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
        · refine ⟨acc[j], ?_, hzn⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds]; split <;> simp_all; exact hj⟩
      · simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
    · exact ⟨fun _ h => h, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩

/-- `evictSameSource` keeps a route of every network it is given one of. -/
theorem evict_has {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ evictSameSource rs, y.network = x.network := by
  unfold evictSameSource
  rw [← Array.foldl_toList]
  refine foldl_has _ (fun (x : Route) (acc : Array Route) => ∃ y ∈ acc, y.network = x.network) ?_ rs.toList #[] x
    (Array.mem_toList_iff.mpr hx)
  intro acc r
  dsimp only
  split
  · exact ⟨fun y ⟨z, hz, hzn⟩ => ⟨z, Array.mem_push_of_mem _ hz, hzn⟩,
      ⟨r, Array.mem_push_self, rfl⟩⟩
  · refine ⟨fun y ⟨z, hz, hzn⟩ => ?_, ⟨r, Array.mem_push_self, rfl⟩⟩
    by_cases hs : ((z.network, z.bgp.map (·.receivedFrom), z.bgp.map (·.pathId)) !=
        (r.network, r.bgp.map (·.receivedFrom), r.bgp.map (·.pathId))) = true
    · exact ⟨z, Array.mem_push_of_mem _ (Array.mem_filter.mpr ⟨hz, hs⟩), hzn⟩
    · simp only [bne_iff_ne, ne_eq, Decidable.not_not, Prod.mk.injEq] at hs
      exact ⟨r, Array.mem_push_self, by rw [← hzn, hs.1]⟩


/-- A route that redistribution originates from the old main RIB gives a candidate of its
network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) (by simpa [bgpOrigination] using hm)
    refine collect_mem horig (x := (name, mech)) (by simpa [bgpOrigination] using hm) hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[z])
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_has p hzo
  obtain ⟨w, hw, hwn⟩ := evict_has (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  exact ⟨w, hw, hwn.trans hyn⟩

/-- A router sends, over a session without add-path, the export of each of its best paths that
it originated itself, when it exports from its BGP RIB. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hself : k.config.exportBgpFromBgpRib = true)
    (hrf : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · simp [hself, hrf, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-- **Where candidates come from**, keeping the policy a redistributed route comes from: a
candidate of the BGP RIB is a main-RIB route redistributed by one of the router's origination
policies, an announcement, an import of what a neighbor sends, an import of what a peer
outside the network announces, or an aggregate. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech, (name, mech) ∈ bgpOrigination r.config p ∧ ∃ pol,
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
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, hnm, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

end FatTree.Irregular.K20.Sol
