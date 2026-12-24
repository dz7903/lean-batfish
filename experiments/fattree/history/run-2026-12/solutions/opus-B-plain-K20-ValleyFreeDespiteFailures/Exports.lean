import experiments.fattree.runs.trial.Transfer

/-!
# What a router sends, and what a router offers its main RIB
-/

namespace FatTreeVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

/-- With BGP routes exported from the BGP RIB and no add-path, every route a router sends is
the export of one of its best paths. -/
theorem exports_best {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (h : k.exports ks s = .ok xs) (hrib : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ xs) : ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rw [hgen] at hgens
    simp [Router.collect, pure, Except.pure] at hgens
    subst hgens
    simp only [Array.foldl_empty] at hy
    obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
    simp only [hadd] at hzs
    simp [bind, Except.bind, pure, Except.pure] at hzs
    subst hzs
    have hyr : y = r' := by simpa using hy
    subst hyr
    have hq := Array.mem_toList_iff.mp hq
    unfold Router.exportPairs at hpairs
    simp only [] at hpairs
    split at hpairs
    case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
    case h_1 p' _ =>
      obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
      simp only [hrib, ↓reduceIte, pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hpairs
      subst hpairs
      simp only [Array.append_empty] at hq
      obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hfrom hq
      simp only [hadd, Bool.false_eq_true, ↓reduceIte] at hx
      split at hws
      · obtain ⟨o, ho, hws⟩ := bind_ok hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r'' =>
          have hq' : r = x ∧ y = r'' := by simpa using hq
          refine ⟨x, Array.mem_toList_iff.mp hx, ?_⟩
          rw [hq'.2]; exact ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq

/-- A router sends, over a session that advertises inactive routes, the export of each of its
best paths. -/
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

/-- A route with the least main-RIB preference that is not marked non-routing enters the main
RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

end FatTreeVF
