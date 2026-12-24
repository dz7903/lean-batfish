import experiments.fattree.runs.trial.Transfer
import experiments.fattree.runs.trial.Facts

/-!
# Lemmas about one router's update, for routers without OSPF, IS-IS, statics or aggregates
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

/-! ## What a router sends -/

/-- With `exportBgpFromBgpRib`, no add-path and no routes generated for the neighbor, a router
sends exports of its best paths only. -/
theorem exports_from {k : Router} {ks : RouterState} {s : Bgp.Session} {ys : Array Route}
    (h : k.exports ks s = .ok ys) (hexp : k.config.exportBgpFromBgpRib = true)
    (hadd : s.additionalPaths = false) (hgen : s.localEnd.peer.generatedRoutes = #[])
    {y : Route} (hy : y ∈ ys) : ∃ x ∈ ks.bgpBest, Bgp.exportRoute k.config s x = .ok (some y) := by
  unfold Router.exports at h
  split at h
  case h_2 => simp [pure, Except.pure] at h; subst h; simp at hy
  case h_1 p hp =>
    obtain ⟨pairs, hpairs, h⟩ := bind_ok h
    obtain ⟨sent, hsent, h⟩ := bind_ok h
    obtain ⟨gens, hgens, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hgens' : gens = #[] := by
      rw [hgen] at hgens
      simp [Router.collect, pure, Except.pure] at hgens
      exact hgens
    subst hgens'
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
      simp only [hp] at hpairs
      obtain ⟨fromRib, hrib, hpairs⟩ := bind_ok hpairs
      simp only [hexp, if_true, pure, Except.pure, bind, Except.bind, Except.ok.injEq,
        Array.append_empty] at hpairs
      subst hpairs
      obtain ⟨x, hx, ws, hws, hq⟩ := mem_collect hrib hq
      split at hws
      · obtain ⟨o, ho, hws⟩ := bind_ok hws
        simp only [pure, Except.pure, Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hq
        | some r'' =>
          have hq' : r = x ∧ r' = r'' := by simpa using hq
          have hx := Array.mem_toList_iff.mp hx
          rw [hadd] at hx
          refine ⟨x, hx, ?_⟩
          rw [hyr, hq'.2]; exact ho
      · simp [pure, Except.pure] at hws; subst hws; simp at hq
    · simp at hy

/-- A router sends, over a session that advertises inactive routes, the export of each best
path. -/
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

/-! ## Locally originated routes -/

theorem localBest_keeps {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After the step, a route of each network seen so far remains.
    have step : ∀ q, (q = a.network ∨ ∃ y ∈ acc, y.network = q) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = q := by
      intro q hq
      simp only []
      split
      · rcases hq with rfl | ⟨y, hy, hyq⟩
        · exact ⟨a, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyq⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · rcases hq with rfl | ⟨y, hy, hyq⟩
          · refine ⟨a, ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
            by_cases hij : i = j
            · subst hij
              refine ⟨a, ?_, hpi.1 ▸ hyq⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
            · refine ⟨acc[j], ?_, hyq⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds hj, if_neg hij]⟩
        · rcases hq with rfl | h
          · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
          · exact h
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (step _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (step _ (Or.inr h))

/-! ## Where candidates come from -/

/-- `bgpCandidates_from`, remembering which origination policy a redistributed route went
through. -/
theorem bgpCandidates_from' {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) :
    (∃ name mech, (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) ∧ ∃ pol,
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
    obtain ⟨⟨name, mech⟩, hmem, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      exact ⟨name, mech, hmem, pol, hpol, x, Array.mem_toList_iff.mp hx, mem_ret_toArray hws hy⟩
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

/-! ## The parts of an update -/

theorem ospfStep_none {r : Router} (h : r.ospf = none) (X : Nat → RouterState) (old : RouterState) :
    r.ospfStep X old = .ok (#[], #[], #[], #[], #[]) := by
  unfold Router.ospfStep; simp [h, pure, Except.pure]

theorem isisStep_none {net : Array Router} {r : Router} (h : r.isis = none) (X : Nat → RouterState)
    (old : RouterState) : r.isisStep net X old = .ok (#[], #[], #[]) := by
  unfold Router.isisStep; simp [h, pure, Except.pure]

theorem activeStatics_none {r : Router} (h : r.conditionalStatics = #[]) (main : Rib) :
    r.activeStatics main = .ok #[] := by
  unfold Router.activeStatics; simp [h, Router.collect, pure, Except.pure]

theorem generated_none {r : Router} (h : r.vrf.generatedRoutes = #[]) (main : Array Route) :
    r.generated main = .ok #[] := by
  unfold Router.generated; simp [h, pure, Except.pure]

/-- The shape of an update of a router without OSPF, IS-IS, conditional statics, generated
routes or multipath. -/
theorem step_shape {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hospf : r.ospf = none)
    (hisis : r.isis = none) (hstat : r.conditionalStatics = #[])
    (hgen : r.vrf.generatedRoutes = #[]) {p : BgpProcess} (hp : r.bgp = some p)
    (hmp : p.multipathEbgp = false) (hmp' : p.multipathIbgp = false) :
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
        (X r.index).bgp cands ∧
      st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, hbgp, hstatS, hgensS, _, _, hmain⟩ :=
    step_parts h
  rw [ospfStep_none hospf] at hospfS
  rw [isisStep_none hisis] at hisisS
  rw [activeStatics_none hstat] at hstatS
  rw [generated_none hgen] at hgensS
  cases hospfS; cases hisisS; cases hstatS; cases hgensS
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨cands, hc, hsel, ?_⟩
  rw [hmain, hp]
  simp [exposed, Bgp.ribSettings, hmp, hmp']

end Trial
