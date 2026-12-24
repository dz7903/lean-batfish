import experiments.fattree.runs.trial.Facts

/-! One update of a fat-tree router, decomposed. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

theorem states_val {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states]

theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hz : zeroB b = true) :
    b ∈ mainRib rs := by
  simp only [zeroB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
  obtain ⟨⟨⟨ha, hm⟩, hnr⟩, _⟩ := hz
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- What an update of router `v` is made of. -/
structure StepInfo (N : Network) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (st : RouterState) : Prop where
  cands : ∃ p cands, N.routers[v].bgp = some p ∧
    N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
      .ok cands ∧
    (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands
  main : ∃ rs, st.main = mainRib rs ∧ (∀ b ∈ N.routers[v].base, b ∈ rs) ∧
    ∀ y ∈ rs, y ∈ N.routers[v].base ∨ y ∈ st.bgp ∨ y ∈ st.bgpBest

theorem stepInfo {C : Ctx} {N : Network} (hc : AllFacts C N) (hs : N.stepCheck = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) :
    StepInfo N v Y (N.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hs v Y #[] (by simp)
  rw [hupd]
  obtain ⟨p, hp, hf⟩ := hc.router v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  rw [hf.index, states_val] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨⟨p, cands, hp, hcands, hsel⟩, ?_⟩
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hf.stat] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens
    rw [show N.routers[v].vrf.generatedRoutes.isEmpty = true by rw [hf.gens]; rfl] at hgens
    simp only [ite_true, pure, Except.pure, Except.ok.injEq] at hgens
    exact hgens.symm
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    simp only [hf.ospf] at hospf
    simp [pure, Except.pure] at hospf
    rw [← hospf]
  have hisis' : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    simp only [hf.isis] at hisis
    simp [pure, Except.pure] at hisis
    rw [← hisis]
  rw [hstat', hgens', hospf', hisis', hp] at hmain
  refine ⟨_, hmain, fun b hb => Array.mem_append_left _ (by simpa using hb), fun y hy => ?_⟩
  simp only [Array.append_empty, Array.mem_append] at hy
  rcases hy with hy | hy
  · exact Or.inl hy
  · have := mem_exposed (Array.mem_filter.mp hy).1
    exact Or.inr this

end FatTreeRF
