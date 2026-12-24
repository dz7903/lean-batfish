import experiments.fattree.runs.trial.Transfer

/-!
# What a router sends and what its BGP RIB selects among

Specializations of the library's facts (`LeanBatfishLib.Lemmas.Routing.BgpRoutes`,
`LeanBatfishLib.Lemmas.Model.Blocks`) to routers that export from their BGP RIB, advertise
inactive routes, have no add-path, no generated routes for neighbors, no announcements and no
aggregates.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## What a router sends -/

/-- Everything a router sends is the export of one of its best paths. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hadd : s.additionalPaths = false)
    (hrib : k.config.exportBgpFromBgpRib = true) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p _ =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    rcases mem_dedupInto hy with hy | hy
    · obtain ⟨⟨r, r'⟩, hq, zs, hzs, hy⟩ := mem_collect hsent hy
      simp only [] at hzs
      split at hzs
      · rename_i hadd'; rw [hadd] at hadd'; cases hadd'
      simp [bind, Except.bind, pure, Except.pure] at hzs
      subst hzs
      have hyr : y = r' := by simpa using hy
      have hq := Array.mem_toList_iff.mp hq
      unfold Router.exportPairs at hpairs
      try simp only [] at hpairs
      split at hpairs
      case h_2 => simp [pure, Except.pure] at hpairs; subst hpairs; simp at hq
      case h_1 p' _ =>
        obtain ⟨fromRib, hribs, hpairs⟩ := bind_ok hpairs
        simp only [hrib, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
          at hpairs
        subst hpairs
        rcases Array.mem_append.mp hq with hq | hq
        · obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hribs hq
          split at hws
          · obtain ⟨o, ho, hws⟩ := bind_ok hws
            simp only [pure, Except.pure, Except.ok.injEq] at hws
            subst hws
            cases o with
            | none => simp at hq
            | some r'' =>
              have hq' : r = x ∧ r' = r'' := by simpa using hq
              have ho' : Bgp.exportRoute k.config s x = .ok (some y) := by
                rw [hyr, hq'.2]; exact ho
              have hx := Array.mem_toList_iff.mp hx
              rw [hadd] at hx
              exact ⟨x, hx, ho'⟩
          · simp [pure, Except.pure] at hws; subst hws; simp at hq
        · simp at hq
    · obtain ⟨g, hg, _⟩ := mem_collect hgens hy
      rw [hgen] at hg; simp at hg

/-- A router sends the export of each of its best paths, when it advertises inactive routes. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hinact : s.advertiseInactive = true) {r : Route}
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
    · simp [hinact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The candidates of the BGP RIB -/

/-- The candidates, in parts: originated routes (through `localBest`) and received ones whose
next hop resolves. -/
theorem bgpCandidates_parts {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain #[] = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) :
    ∃ (originated received : Array Route),
      (∀ y ∈ originated, ∃ nm ∈ policiesOf r.config p, ∃ pol,
        nm.1.bind r.config.routingPolicies.find? = some pol ∧
        ∃ x ∈ old.main, Bgp.redistribute r.config p pol nm.2 x = .ok (some y)) ∧
      (∀ nm ∈ policiesOf r.config p, ∀ pol, nm.1.bind r.config.routingPolicies.find? = some pol →
        ∀ x ∈ old.main, ∀ y, Bgp.redistribute r.config p pol nm.2 x = .ok (some y) →
        y ∈ originated) ∧
      (∀ y ∈ received, ∃ l ∈ r.bgpLinks, ∃ k, net[l.sender]? = some k ∧ ∃ xs,
        k.exports (X l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
          Bgp.importRoute r.config l.session x = .ok (some y)) ∧
      cands = evictSameSource (localBest p originated ++
        received.filter (resolvedIn oldMain)) := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hann' : announced = #[] := by
    rw [hann] at hannd
    simpa [Router.collect, pure, Except.pure] using hannd.symm
  have hext' : external = #[] := by
    simpa [Router.collect, pure, Except.pure] using hextl.symm
  have haggs' : aggs = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    apply Nat.eq_zero_of_not_pos
    intro hpos
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs aggs[0] (Array.getElem_mem hpos)
    rw [hagg] at ha; simp at ha
  subst hann' hext' haggs'
  refine ⟨originated, received, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨(name, mech), hnm, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
  · intro nm hnm pol hpol x hx y hy
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    obtain ⟨name, mech⟩ := nm
    simp only [] at hpol hzs
    rw [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  · intro y hy
    obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
    have hl := Array.mem_toList_iff.mp hl
    split at hzs
    · rename_i k hk
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨l, hl, k, hk, xs, hxs, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  · simp only [Array.append_empty, Array.empty_append]
    rfl

end FatTree.Plain.K20.Proof
