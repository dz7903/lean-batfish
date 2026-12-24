import LeanBatfishLib

/-!
# Facts about one update, for the CB-edges

Generic facts about `Router.step` that the library does not state in the form needed here:

* `mem_mainRib_of_min`: the main RIB keeps a routing route that no offered route for its prefix
  beats;
* `exports_mem_main`: a router that exports from its main RIB sends the export of each
  non-BGP route of its main RIB;
* `localBest_network`, `bgpCandidates_originated`: a route the router originates by
  redistribution leaves a candidate for its prefix.
-/

namespace LeanBatfish.Model

open Reasoning

theorem mem_mainRib_of_min {rs : Array Route} {b : Route} (hb : b ∈ rs)
    (hnr : b.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = b.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference b) = false) :
    b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = b.network
  · right
    exact hmin y hy hyn (by simpa using hynr)
  · left; exact hyn

/-- The attribute policies of generated routes, as `Router.exportPairs` passes them. -/
def genPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

theorem exports_mem_main {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hfr : k.config.exportBgpFromBgpRib = false)
    {r : Route} (hr : r ∈ ks.main) (hb : r.isBgpRoute = false) {e : Route}
    (he : Bgp.exportMainRibRoute k.config s r (genPol k) = .ok (some e)) : e ∈ xs := by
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
    simp only [hfr] at hpairs
    obtain ⟨fromMain, hmain, hpairs⟩ := bind_ok hpairs
    simp only [pure, Except.pure, Except.ok.injEq] at hpairs
    subst hpairs
    refine Array.mem_append_right _ (collect_mem hmain (x := r) (zs := #[(r, e)])
      (Array.mem_toList_iff.mpr hr) ?_ (by simp))
    simp only [hb]
    unfold genPol at he
    simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Replacing an element by one of the same network keeps the networks present. -/
theorem set_keeps {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hr : acc[i].network = r.network) {n : Prefix} (h : ∃ y ∈ acc, y.network = n) :
    ∃ y ∈ acc.set! i r, y.network = n := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  rw [Array.set!_eq_setIfInBounds]
  have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
  refine ⟨(acc.setIfInBounds i r)[j], Array.getElem_mem hj', ?_⟩
  rw [Array.getElem_setIfInBounds hj]
  split
  · rename_i hij; subst hij; exact hr.symm
  · rfl

theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize hf : (fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) = f
  have keep : ∀ acc r n, (∃ y ∈ acc, y.network = n) → ∃ y ∈ f acc r, y.network = n := by
    intro acc r n h
    subst hf
    simp only []
    split
    · obtain ⟨y, hy, hn⟩ := h; exact ⟨y, Array.mem_push.mpr (Or.inl hy), hn⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        rw [getElem!_pos acc i hlt] at *
        exact set_keeps hlt hpi.1 h
      · exact h
  have adds : ∀ acc r, ∃ y ∈ f acc r, y.network = r.network := by
    intro acc r
    subst hf
    simp only []
    split
    · exact ⟨r, Array.mem_push.mpr (Or.inr rfl), rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · rw [getElem!_pos acc i hlt] at *
        exact set_keeps hlt hpi.1 ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (adds acc x)
      · exact Or.inl h
    · exact Or.inr (keep acc a _ h)

/-- A route the router redistributes from its old main RIB leaves a candidate for its prefix. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {pol : RoutingPolicy} (hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if r.config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    simp only [hpol] at hzs
    have hy' : y ∈ zs := collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
    exact collect_mem horig hmem (by simp only [hpol]; exact hzs) hy'
  obtain ⟨z, hz, hzn⟩ := localBest_network p hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hz))
  refine ⟨c, hc, ?_⟩
  have : c.network = z.network := congrArg Prod.fst hck
  rw [this, hzn]

/-- A router that exports from its BGP RIB sends the export of each best path it originated
itself, active in its main RIB or not. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hfr : k.config.exportBgpFromBgpRib = true)
    {r : Route} (hr : r ∈ ks.bgpBest) (hself : (r.bgp.map (·.receivedFrom)) = some .self)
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
    · simp [hfr, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end LeanBatfish.Model
