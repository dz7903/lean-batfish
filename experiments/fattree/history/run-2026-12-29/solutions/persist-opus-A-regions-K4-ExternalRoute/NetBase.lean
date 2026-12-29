import experiments.fattree.runs.trial.Transform

/-!
# Where the routes a router learns come from, and how its main RIB resolves next hops
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- Over a session without add-path, from a router that exports from its BGP RIB and generates
nothing for the neighbor, what it sends is the export of one of its best paths. -/
theorem exports_src {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (h : k.exports ks s = .ok xs) (hap : s.additionalPaths = false) (hfr : k.config.exportBgpFromBgpRib = true)
    (hg : s.localEnd.peer.generatedRoutes = #[]) {x : Route} (hx : x ∈ xs) :
    ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some x) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hx
  case h_1 p hp =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [hg] at hgens
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hgens
    subst hgens
    simp only [Array.foldl_empty] at hx
    obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hx
    simp only [hap, Bool.false_eq_true, ite_false] at hzs
    simp [bind, Except.bind, pure, Except.pure] at hzs
    subst hzs
    simp at hy; subst hy
    have hq := Array.mem_toList_iff.mp hq
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
    simp only [hfr, ite_true, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
    subst hpairs
    simp only [Array.append_empty] at hq
    obtain ⟨r0, hr0, zs, hzs, hq⟩ := mem_collect hrib hq
    simp only [hap, Bool.false_eq_true, ite_false] at hr0
    split at hzs
    · obtain ⟨o, ho, hzs⟩ := bind_ok hzs
      simp only [pure, Except.pure, Except.ok.injEq] at hzs
      subst hzs
      cases o with
      | none => simp at hq
      | some e =>
        simp at hq
        obtain ⟨h1, h2⟩ := hq
        subst h1; subst h2
        exact ⟨_, Array.mem_toList_iff.mp hr0, ho⟩
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hq

/-- A best path is exported when every route is advertised. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route} (hr : r ∈ ks.bgpBest)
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- An export that is computed among the others succeeds. -/
theorem exportRoute_ok_of {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route} (hr : r ∈ ks.bgpBest) :
    ∃ o, Bgp.exportRoute k.config s r = .ok o := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, _⟩ := bind_ok hx
  unfold Router.exportPairs at hpairs
  simp only [hp] at hpairs
  obtain ⟨fromRib, hfrom, _⟩ := bind_ok hpairs
  obtain ⟨zs, hzs⟩ := collect_each hfrom (x := r) (by simp [hap, Array.mem_toList_iff, hr])
  simp only [hadv, Bool.true_or, ite_true] at hzs
  obtain ⟨o, ho, _⟩ := bind_ok hzs
  exact ⟨o, ho⟩

/-! ## The main RIB -/

theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end Company.Trial
