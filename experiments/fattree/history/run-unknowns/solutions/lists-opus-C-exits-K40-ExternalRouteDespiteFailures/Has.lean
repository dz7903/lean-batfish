import experiments.fattree.runs.trial.Step

/-!
# A candidate for the prefix gives *has*

`has_of_cand`: if the BGP RIB of an update has a candidate for `p`, the new state selects an
active route for `p` (`Qc p v 1`): the selection keeps a best path for `p`
(`selectBgp_nonempty`), the main RIB a route for `p` (`mainRib_nonempty`), and the only routes for
`p` it is offered are the best paths (base routes are in the fabric's blocks, the router has no
static, generated, OSPF or IS-IS routes, and no multipath).
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- Every router runs BGP. -/
theorem bgp_ok : ∀ i : Fin n, (R i).bgp.isSome = true := by native_decide

theorem multipath_ok : ∀ i : Fin n, ((R i).bgp.map fun pp => (Bgp.ribSettings pp).multipath).getD true = false := by
  native_decide

theorem has_of_cand {p : Prefix} (hp : External p) {S : List Nat} {v : Fin n}
    {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : (R v).step network.routers X x = .ok st) (hinv : Inv p S v st)
    {pp : BgpProcess} (hpp : (R v).bgp = some pp) {cands : Array Route}
    (hc : (R v).bgpCandidates network.routers pp X (X (R v).index)
      (Rib.ofRoutes (X (R v).index).main) x = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcp : c.network = p) : Qc p v 1 st := by
  obtain ⟨hstat0, hgen0, -, -, -, hospf0, hisis0, -, -, -, -⟩ := empties_ok v
  have hmp : (Bgp.ribSettings pp).multipath = false := by
    have := multipath_ok v
    rw [hpp] at this
    simpa using this
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  obtain ⟨cands', hc', hres⟩ := Router.bgpStep_cands hpp hbgp
  rw [hc] at hc'
  cases hc'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings pp) (Rib.ofRoutes (X (R v).index).main)
      (X (R v).index).bgp cands).2 := congrArg Prod.snd hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pp)
    (main := Rib.ofRoutes (X (R v).index).main) (old := (X (R v).index).bgp) hcm
  rw [← hbest] at hb
  have hbp : b.network = p := hbn.trans hcp
  have hbnr : b.nonRouting = false := by
    have := (Every.ofKeepsP hinv.1).2.2.1 b hb (by simp [InBlock, block, hbp])
    exact this.1.1
  -- The routes offered to the main RIB.
  have hospfE : ospfRes.2.2.2.2 = #[] := by
    simp [Router.ospfStep, hospf0, pure, Except.pure] at hospf
    rw [← hospf]
  have hisisE : isisRes.2.2 = #[] := by
    simp [Router.isisStep, hisis0, pure, Except.pure] at hisis
    rw [← hisis]
  have hstatE : stat = #[] := by
    simp [Router.activeStatics, hstat0, Router.collect, pure, Except.pure] at hstat
    exact hstat
  have hgensE : gens = #[] := by
    simp [Router.generated, hgen0, pure, Except.pure] at hgens
    exact hgens
  rw [hospfE, hisisE, hstatE, hgensE] at hmain
  simp only [hpp, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  obtain ⟨y, hy, hyp⟩ := mainRib_nonempty (rs := (R v).base ++ #[] ++ #[] ++ #[] ++ #[] ++
    st.bgpBest.filter (!·.nonRouting)) ⟨b, by simp [hb, hbnr], hbp, hbnr⟩
  have hyb : y ∈ st.bgpBest := by
    have := mem_mainRib hy
    simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at this
    rcases this with hyb | ⟨hyb, -⟩
    · exfalso
      have hb' := base_ok v y hyb
      simp only [List.any_eq_true] at hb'
      obtain ⟨q, hq, hcq⟩ := hb'
      rw [hyp, hp q hq] at hcq
      cases hcq
    · exact hyb
  simp only [Qc, Nat.one_ne_zero, ↓reduceIte]
  refine ⟨y, hyb, hyp, ?_⟩
  rw [hmain]
  exact isActive_mainRib hy

end FatTree.Exits.K40.Trial
