import experiments.fattree.runs.trial.Cands

/-!
# A router's update, for the routers of the fat tree

The main RIB an update builds (no OSPF, IS-IS, static or generated routes), the routes of
distance 0 that it always keeps, and the originated routes `localBest` keeps.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- A routing route of distance 0 and metric 0 is never beaten in the main RIB. -/
theorem mem_mainRib_top {rs : Array Route} {c : Route} (hc : c ∈ rs) (htop : topB c = true) :
    c ∈ mainRib rs := by
  simp only [topB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at htop
  obtain ⟨⟨⟨ha, hm⟩, hnr⟩, _⟩ := htop
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The main RIB an update builds, for a router without OSPF, IS-IS, conditional static and
generated routes. -/
theorem step_main {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hospf : r.ospf = none)
    (hisis : r.isis = none) (hstat : r.conditionalStatics = #[])
    (hgen : r.vrf.generatedRoutes = #[]) :
    r.bgpStep net X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok (st.bgp, st.bgpBest) ∧
    st.main = mainRib (r.base ++ (match r.bgp with
      | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
      | none => #[]).filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, hbgp, hstat', hgens, _, _, hmain⟩ :=
    step_parts h
  refine ⟨hbgp, ?_⟩
  have ho : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospfStep
    simp only [hospf, pure, Except.pure, Except.ok.injEq] at hospfStep
    subst hospfStep; rfl
  have hi : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisisStep
    simp only [hisis, pure, Except.pure, Except.ok.injEq] at hisisStep
    subst hisisStep; rfl
  have hs : stat = #[] := by
    unfold Router.activeStatics at hstat'
    simp only [hstat, Array.toList_empty, Router.collect, pure, Except.pure,
      Except.ok.injEq] at hstat'
    exact hstat'.symm
  have hg : gens = #[] := by
    unfold Router.generated at hgens
    simp only [hgen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hgens
    exact hgens.symm
  rw [hmain, ho, hi, hs, hg]
  simp only [Array.append_empty]
  rfl

theorem foldl_keepsNets {f : Array Route → Route → Array Route}
    (hf : ∀ acc r, (∀ y ∈ acc, ∃ z ∈ f acc r, z.network = y.network) ∧
      ∃ z ∈ f acc r, z.network = r.network) {x : Route} :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).2
      · exact Or.inl h
    · obtain ⟨z, hz, hzy⟩ := (hf acc a).1 y hy
      exact Or.inr ⟨z, hz, hzy.trans hyx⟩

/-- `localBest` keeps a route of each prefix it is given one for. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keepsNets ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a
  simp only []
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    rw [Array.findIdx?_eq_some_iff_getElem] at hi
    obtain ⟨hlt, hpi, _⟩ := hi
    have hnet : acc[i].network = a.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · refine ⟨fun y hy => ?_, ⟨a, ?_, rfl⟩⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hji : j = i
        · subst hji
          exact ⟨a, by rw [Array.set!]; exact Array.mem_setIfInBounds hj, hnet.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.setIfInBounds i a)[j]'(by simpa using hj) = acc[j] :=
            Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
          rw [Array.set!, ← this]
          exact Array.getElem_mem _
      · rw [Array.set!]; exact Array.mem_setIfInBounds hlt
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩

end FatTree.Plain.K20.Proof
