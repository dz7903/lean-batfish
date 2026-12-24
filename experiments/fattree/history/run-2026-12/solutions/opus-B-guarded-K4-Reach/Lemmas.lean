import LeanBatfishLib

/-!
# Helper lemmas about one router's update

* `exports_mem'`: `exports_mem` for any best path that the export keeps, such as one the
  router originated (with `exportBgpFromBgpRib`);
* `localBest_network`: locally originated routes keep a route of each prefix;
* `mainRib_nonRouting`: main RIBs hold routing routes only.
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose steps keep a route of every prefix seen, and add one of the prefix of the
element they process. -/
theorem foldl_network {α : Type} (f : Array Route → α → Array Route) (net : α → Prefix)
    (hmono : ∀ acc a q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ f acc a, y.network = q)
    (hnew : ∀ acc a, ∃ y ∈ f acc a, y.network = net a) :
    ∀ (l : List α) (acc : Array Route) (q : Prefix),
      ((∃ a ∈ l, net a = q) ∨ ∃ y ∈ acc, y.network = q) →
      ∃ y ∈ l.foldl f acc, y.network = q := by
  intro l
  induction l with
  | nil =>
    intro acc q h
    rcases h with ⟨a, ha, _⟩ | h
    · cases ha
    · exact h
  | cons a as ih =>
    intro acc q h
    simp only [List.foldl_cons]
    apply ih
    rcases h with ⟨b, hb, hbq⟩ | h
    · rcases List.mem_cons.mp hb with rfl | hb
      · right; obtain ⟨y, hy, hyn⟩ := hnew acc b; exact ⟨y, hy, hyn.trans hbq⟩
      · exact Or.inl ⟨b, hb, hbq⟩
    · exact Or.inr (hmono acc a q h)

theorem mem_set!_network {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) {q : Prefix} (h : ∃ y ∈ acc, y.network = q) :
    ∃ y ∈ acc.set! i r, y.network = q := by
  obtain ⟨y, hy, hyq⟩ := h
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    refine ⟨r, ?_, hnet ▸ hyq⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
  · refine ⟨acc[j], ?_, hyq⟩
    simp only [Array.set!_eq_setIfInBounds]
    exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by grind⟩

/-- Locally originated routes keep a route of each prefix. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network _ (·.network) ?_ ?_ _ _ _ (Or.inl ⟨x, Array.mem_toList_iff.mpr hx, rfl⟩)
  · intro acc r q h
    dsimp only
    split
    · obtain ⟨y, hy, hyq⟩ := h; exact ⟨y, Array.mem_push_of_mem _ hy, hyq⟩
    · rename_i i hi
      obtain ⟨hlt, hpred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      split
      · exact mem_set!_network hlt hpred.1 h
      · exact h
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpred, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      split
      · refine ⟨r, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpred.1⟩

/-- Main RIBs hold routing routes only. -/
theorem mainRib_nonRouting {rs : Array Route} {m : Route} (h : m ∈ mainRib rs) :
    m.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

/-- A route the router originates by redistributing a route of its old main RIB leaves a
candidate for its prefix. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x y : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z1, hz1, hz1n⟩ := localBest_network (p := p) hyo
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hz1) :
      z1 ∈ localBest p originated ++ _ ++ _)
  exact ⟨z, hz, (congrArg Prod.fst hzk).trans hz1n⟩

end LeanBatfish.Model
