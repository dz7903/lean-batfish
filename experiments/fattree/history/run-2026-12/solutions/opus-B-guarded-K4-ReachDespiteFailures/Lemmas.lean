import LeanBatfishLib

/-!
# Lemmas about one router's update, not in the library

* `exports_mem'`: `exports_mem` for a best path that is kept because it was received from the
  router itself (with `exportBgpFromBgpRib`), or because it is active.
* `localBest_network`, `bgpCandidates_redist`: a route redistributed from the main RIB gives a
  BGP candidate for its network.
-/

namespace LeanBatfish.Model

open Reasoning Policy

theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  rcases hkeep with ⟨h1, h2⟩ | hact
  case inr => exact exports_mem hx hp hap hr hact he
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
    · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-! ## Redistributed routes are candidates -/

/-- A fold whose steps keep a route of each network they had, and add one of the element's
network, ends with a route of the network of each element. -/
theorem foldl_cover {α : Type} {f : Array Route → α → Array Route} {g : α → Route}
    (hkeep : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network)
    (hnew : ∀ acc a, ∃ y' ∈ f acc a, y'.network = (g a).network) :
    ∀ (l : List α) (init : Array Route),
      (∀ y ∈ init, ∃ y' ∈ l.foldl f init, y'.network = y.network) ∧
      ∀ a ∈ l, ∃ y' ∈ l.foldl f init, y'.network = (g a).network := by
  intro l
  induction l with
  | nil => intro init; exact ⟨fun y hy => ⟨y, hy, rfl⟩, by simp⟩
  | cons a as ih =>
    intro init
    obtain ⟨ih1, ih2⟩ := ih (f init a)
    refine ⟨fun y hy => ?_, fun b hb => ?_⟩
    · obtain ⟨y1, hy1, hn1⟩ := hkeep init a y hy
      obtain ⟨y2, hy2, hn2⟩ := ih1 y1 hy1
      exact ⟨y2, hy2, hn2.trans hn1⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨y1, hy1, hn1⟩ := hnew init b
        obtain ⟨y2, hy2, hn2⟩ := ih1 y1 hy1
        exact ⟨y2, hy2, hn2.trans hn1⟩
      · exact ih2 b hb

theorem set_cover {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) :
    ∀ y ∈ acc, ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩, hn.symm⟩
  · exact ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
      Array.getElem_setIfInBounds_ne hj hij⟩, rfl⟩

theorem mem_set_self {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size) :
    r ∈ acc.set! i r := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩

/-- `localBest` keeps a route of each network it is offered. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_cover (g := id) ?_ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  · intro acc r y hy
    simp only []
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact set_cover hlt hp.1 y hy
      · exact ⟨y, hy, rfl⟩
  · intro acc r
    simp only [id]
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · exact ⟨r, mem_set_self hlt, rfl⟩
      · simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩

/-- A route that a redistribution policy of the router makes from a route of its old main RIB
gives a candidate of the BGP RIB for its network. -/
theorem bgpCandidates_redist {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs⟩ := collect_each horig hm
  have hyz : y ∈ zs := by
    have hzs' := hzs
    simp only [hpol] at hzs'
    exact collect_mem hzs' (Array.mem_toList_iff.mpr hx) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hm hzs hyz
  obtain ⟨y1, hy1, hn1⟩ := localBest_network p hyo
  obtain ⟨y2, hy2, hn2⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have : y2.network = y1.network := congrArg (·.1) hn2
  rw [this, hn1]

end LeanBatfish.Model
