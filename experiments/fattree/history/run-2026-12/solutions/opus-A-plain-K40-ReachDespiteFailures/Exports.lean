import experiments.fattree.runs.trial.Export

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- With `advertise-inactive`, a router sends the export of each of its best paths. -/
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

/-- What a router sends is the export of one of its best paths, when it exports from its BGP
RIB, without add-path, and generates no route for the neighbor. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) (hrib : k.config.exportBgpFromBgpRib = true)
    (hap : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ xs) : ∃ r ∈ ks.bgpBest, Bgp.exportRoute k.config s r = .ok (some y) := by
  unfold Router.exports at hx
  split at hx
  case h_2 => simp [pure, Except.pure] at hx; subst hx; simp at hy
  case h_1 p hp =>
    obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
    obtain ⟨sent, hsent, hx⟩ := bind_ok hx
    obtain ⟨gens, hgens, hx⟩ := bind_ok hx
    simp only [pure, Except.pure, Except.ok.injEq] at hx
    subst hx
    rw [hgen] at hgens
    simp [Router.collect, pure, Except.pure] at hgens
    subst hgens
    have hy' : y ∈ sent := by simpa using hy
    obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy'
    simp only [hap] at hzs
    simp [bind, Except.bind, pure, Except.pure] at hzs
    subst hzs
    have hyr : y = r' := by simpa using hy
    subst hyr
    have hq := Array.mem_toList_iff.mp hq
    unfold Router.exportPairs at hpairs
    simp only [hp, hrib] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    simp [pure, Except.pure, bind, Except.bind] at hpairs
    subst hpairs
    have hq : (r, y) ∈ fromRib := by simpa using hq
    obtain ⟨x, hxm, ws, hws, hq⟩ := mem_collect hfrom hq
    simp only [hap] at hxm
    split at hws
    · obtain ⟨o, ho, hws⟩ := bind_ok hws
      simp only [pure, Except.pure, Except.ok.injEq] at hws
      subst hws
      cases o with
      | none => simp at hq
      | some r'' =>
        have hq' : r = x ∧ y = r'' := by simpa using hq
        obtain ⟨rfl, rfl⟩ := hq'
        exact ⟨r, by simpa using hxm, ho⟩
    · simp [pure, Except.pure] at hws; subst hws; simp at hq

end FatTreeProof
