import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Facts about one router's update used by the proof

Generic lemmas, about any router: locally originated routes keep a route of each network
(`localBest_cover`); a router sends the export of each best path it keeps for export
(`exports_mem'`); the routes in a block offered to the main RIB (`step_main_split`); and
the computed valley-freeness test (`upThenDown_of`).
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_cover (p : BgpProcess) {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ c ∈ localBest p rs, c.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hy' : y ∈ rs.toList := Array.mem_toList_iff.mpr hy
  generalize rs.toList = l at hy'
  -- One step keeps a route of each network it had, and adds one of the new route's network.
  have hstep : ∀ (acc : Array Route) (r : Route),
      let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
      (∀ c ∈ acc, ∃ c' ∈ acc', c'.network = c.network) ∧ ∃ c' ∈ acc', c'.network = r.network := by
    intro acc r
    simp only []
    split
    · exact ⟨fun c hc => ⟨c, Array.mem_push_of_mem _ hc, rfl⟩, ⟨r, by simp, rfl⟩⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hget : acc[i]! = acc[i] := by simp [hlt]
      split
      · refine ⟨fun c hc => ?_, ?_⟩
        · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hc
          by_cases hij : i = j
          · subst hij
            refine ⟨r, ?_, hp.1.symm⟩
            refine Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hlt], ?_⟩
            simp [Array.set!]
          · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simp [Array.set!, hj], ?_⟩, rfl⟩
            simp only [Array.set!]; rw [Array.getElem_setIfInBounds hj]; exact if_neg hij
        · refine ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simp [Array.set!, hlt], ?_⟩, rfl⟩
          simp [Array.set!]
      · exact ⟨fun c hc => ⟨c, hc, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hp.1⟩⟩
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (y ∈ l ∨ ∃ c ∈ acc, c.network = y.network) →
      ∃ c ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        c.network = y.network from h l #[] (Or.inl hy')
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨hkeep, hnew⟩ := hstep acc a
    rcases h with h | ⟨c, hc, hcn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr hnew
      · exact Or.inl h
    · obtain ⟨c', hc', hn⟩ := hkeep c hc
      exact Or.inr ⟨c', hc', hn.trans hcn⟩

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export: one active in its main RIB, or (exporting from the BGP RIB) one it originated. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · have hk : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        rcases hkeep with h | h <;> simp [h]
      simp only [hk, if_true, he, bind, Except.bind, pure, Except.pure]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Without multipath, the routes a BGP RIB exposes are its best paths. -/
theorem exposed_noMP {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

/-- The routes offered to the main RIB, with the block checks: the base routes, routes outside
the block, and what the BGP RIB exposes. -/
theorem step_main_split {block : Prefix → Bool} {U : Nat → Array Route}
    {menu : Nat → Ip → Array Route} {N : Network} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step N.routers X input = .ok st)
    (hc : N.blockRouterCheck block U menu r = true)
    (hold : KeepsBlock block (U r.index) (X r.index))
    (hospf : ∀ l ∈ r.ospfLinks, KeepsBlock block (U l.sender) (X l.sender))
    (hisis : ∀ l ∈ r.isisLinks, KeepsBlock block (U l.sender) (X l.sender)) :
    ∃ others, Every (fun y => ¬ InBlock block y) others ∧
      st.main = mainRib (r.base ++ others ++ (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, hstat⟩, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospfc⟩, hisisc⟩, _⟩ := hc
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, _, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  have ho := ospfStep_block hospfStep (every_outside_of_all hol) hospfc hold
    (fun l hl => ⟨_, hospf l hl⟩)
  have hi := isisStep_block hisisStep (every_outside_of_all hi1) (every_outside_of_all hi2)
    hisisc hold (fun l hl => ⟨_, hisis l hl⟩)
  have hstat'' : Every (fun y => ¬ InBlock block y) stat := by
    intro y hy
    obtain ⟨x, hx, zs, hzs, hy⟩ := mem_collect hstat' hy
    have : y = x := by
      simp only [] at hzs
      split at hzs
      · obtain ⟨_, _, hzs⟩ := bind_ok hzs
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
      all_goals
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hzs
        subst hzs; split at hy <;> simp_all
    subst this
    exact every_outside_of_all hstat y (Array.mem_toList_iff.mp hx)
  have hgens' : Every (fun y => ¬ InBlock block y) gens := by
    intro y hy
    unfold Router.generated at hgens
    split at hgens
    · simp [pure, Except.pure] at hgens; subst hgens; simp at hy
    · obtain ⟨g, hgm, zs, hzs, hy⟩ := mem_collect hgens hy
      show ¬ block y.network = true
      rw [activate_network (mem_ret_toArray hzs hy)]
      simp only [Array.all_eq_true'] at hgen
      exact outside_of_outsideB (hgen g (Array.mem_toList_iff.mp hgm))
  refine ⟨stat ++ gens ++ ospfRes.2.2.2.2 ++ isisRes.2.2, ?_, ?_⟩
  · have := ho.2.2.2.2
    have := hi.2.2
    every
  · rw [hmain]
    simp only [Array.append_assoc]
    rfl

/-! ## Valley-freeness -/

theorem upThenDown_of {l : List Nat}
    (h : ((List.range (l.length + 1)).any fun k =>
      decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))) = true) :
    FatTree.UpThenDown l := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

end FatTree.Guarded.K40.Trial
