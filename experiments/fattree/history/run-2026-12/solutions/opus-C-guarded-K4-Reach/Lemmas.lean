import experiments.fattree.runs.trial.Facts

/-!
# Facts about one router's update, for the CB-graph's conditions
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy

/-- A router sends, over a session without add-path, the export of each best path it keeps for
export: one it originated (when it exports from its BGP RIB), or one active in its main RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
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
    · rcases hkeep with ⟨h1, h2⟩ | h
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## `localBest` keeps a route of each prefix -/

/-- The key `localBest` groups routes by. -/
def lbKey (x : Route) : Prefix × OriginMechanism :=
  (x.network, (x.bgp.map (·.originMechanism)).getD .learned)

theorem localBest_step (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (fun (acc : Array Route) (r : Route) =>
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc r
    (∃ y ∈ acc', lbKey y = lbKey r) ∧ (∀ x ∈ acc, ∃ y ∈ acc', lbKey y = lbKey x) := by
  intro acc'
  show (∃ y ∈ acc', lbKey y = lbKey r) ∧ (∀ x ∈ acc, ∃ y ∈ acc', lbKey y = lbKey x)
  simp only [acc']
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun x hx => ⟨x, Array.mem_push_of_mem _ hx, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hk : lbKey acc[i] = lbKey r := by simp [lbKey, hpi.1, hpi.2]
    split
    · rw [Array.set!_eq_setIfInBounds]
      refine ⟨⟨r, Array.mem_setIfInBounds hlt, rfl⟩, fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
      by_cases hij : i = j
      · subst hij
        exact ⟨r, Array.mem_setIfInBounds hlt, hk.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have hj' : j < (acc.setIfInBounds i r).size := by rw [Array.size_setIfInBounds]; exact hj
        have := Array.getElem_mem hj'
        rw [Array.getElem_setIfInBounds hj, if_neg hij] at this
        exact this
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hk⟩, fun x hx => ⟨x, hx, rfl⟩⟩

/-- `localBest` keeps a route of the prefix of each route it is given. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, lbKey y = lbKey x) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        lbKey y = lbKey x by
    obtain ⟨y, hy, hk⟩ := this _ #[] (Or.inl hx)
    exact ⟨y, hy, congrArg Prod.fst hk⟩
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    obtain ⟨h1, h2⟩ := localBest_step p acc a
    rcases h with h | ⟨y, hy, hk⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr h1
      · exact Or.inl h
    · obtain ⟨y', hy', hk'⟩ := h2 y hy
      exact Or.inr ⟨y', hy', hk'.trans hk⟩

/-! ## A router's update -/

/-- The update of a router without OSPF, IS-IS, conditional static routes and generated routes,
whose BGP RIB is not multipath: its BGP step, and its main RIB from its base routes and its
best paths. -/
theorem step_struct {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hospf : r.ospf = none)
    (hisis : r.isis = none) (hcs : r.conditionalStatics = #[]) (hgen : r.vrf.generatedRoutes = #[])
    {p : BgpProcess} (hp : r.bgp = some p) (hmp : (Bgp.ribSettings p).multipath = false) :
    r.bgpStep net X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok (st.bgp, st.bgpBest) ∧
    st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, ho, hi, hb, hs, hg, -, -, hmain⟩ := step_parts h
  refine ⟨hb, ?_⟩
  unfold Router.ospfStep at ho
  simp only [hospf, pure, Except.pure, Except.ok.injEq] at ho
  subst ho
  unfold Router.isisStep at hi
  simp only [hisis, pure, Except.pure, Except.ok.injEq] at hi
  subst hi
  unfold Router.activeStatics at hs
  simp only [hcs, Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hs
  subst hs
  unfold Router.generated at hg
  simp only [hgen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hg
  subst hg
  rw [hmain, hp]
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte, Array.append_empty]

end FatTree.Guarded.K4.Proof
