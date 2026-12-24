import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# General lemmas about one router's update
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx ⊢
  suffices ∀ (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl _ acc, y.network = x.network from this _ (Or.inl hx)
  clear hx
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right
        split
        · exact ⟨x, Array.mem_push_self, rfl⟩
        · rename_i i hi
          obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
          split
          · simp only [Array.set!_eq_setIfInBounds]
            exact ⟨x, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, rfl⟩
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
      · exact Or.inl h
    · right
      split
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · simp only [Array.set!_eq_setIfInBounds]
          obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
          by_cases hij : i = j
          · subst hij
            exact ⟨a, Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩, hpi.1.symm ▸ hyn⟩
          · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
              by rw [Array.getElem_setIfInBounds_ne (by simpa using hj) hij]⟩, hyn⟩
        · exact ⟨y, hy, hyn⟩

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (rename_i ho _; subst h; rw [Policy.process_protocol ho]; split <;> simp)

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [Policy.process_protocol ho]; rfl
    · cases h

/-- With no announcements, aggregates or input, the candidates of the BGP RIB are BGP routes:
none is a connected route. -/
theorem bgpCandidates_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∀ y ∈ cands, y.protocol ≠ .connected := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_protocol hx]; decide
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hx with h | h <;> rw [h] <;> decide
  · simp at ha
  · obtain ⟨a, ha, _⟩ := Reasoning.aggregateRoutes_network hys y hy
    rw [hagg] at ha; simp at ha

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- `exports_mem`, for a best path that the router keeps for export because it originated it
(Cisco) or because it is active. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : ((k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes ks.main).isActive r) = true)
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
    have hkeep' : (s.advertiseInactive ||
        (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
        Bgp.isReflectable r p.clientToClientReflection s ||
        (Rib.ofRoutes ks.main).isActive r) = true := by
      simp only [Bool.or_eq_true] at hkeep ⊢
      rcases hkeep with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    refine hsub _ (LeanBatfish.Model.collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep', ↓reduceIte]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine LeanBatfish.Model.collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_
    (by simp)
  simp only [hap]
  rfl

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The main RIB keeps a routing route that no route of its prefix is strictly preferred to. -/
theorem mem_mainRib_of_min {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = b.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference b) = false) :
    b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = b.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A route of distance and metric 0 is kept by the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (hk : Rib.mainPreference b = (0, 0)) : b ∈ mainRib rs :=
  mem_mainRib_of_min hb hnr fun y _ _ _ => by
    rw [hk]; simp [Rib.morePreferred]

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- A route the router redistributes from its old main RIB gives a candidate of its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hpol : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hfind : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy' : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig (x := (name, mech)) (by
      simpa [bgpOrigination] using hpol)
    refine collect_mem horig (x := (name, mech)) (by simpa [bgpOrigination] using hpol) hzs ?_
    simp only [hfind] at hzs
    obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hx)
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) hws ?_
    simp only [hy, bind, Except.bind, pure, Except.pure] at hws
    cases hws
    simp
  obtain ⟨y1, hy1, hn1⟩ := localBest_network (p := p) hy'
  obtain ⟨y2, hy2, hk2⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  exact ⟨y2, hy2, (congrArg Prod.fst hk2).trans hn1⟩

end FatTree.Guarded.K20.Trial
