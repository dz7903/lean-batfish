import experiments.fattree.runs.trial.Setup

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {P : Params}

theorem states_fin (Y : Fin P.N.size → RouterState) (i : Fin P.N.size) :
    P.N.states Y i.val = Y i := by
  simp [Network.states]

theorem bgp_eq {i : Fin P.N.size} (h : RouterOK P i) :
    P.N.routers[i.val].bgp = some (procOf P.N.routers[i.val]) := by
  have := h.bgpSome
  unfold procOf
  cases hb : P.N.routers[i.val].bgp <;> simp_all

theorem exposed_nomp {i : Fin P.N.size} (h : RouterOK P i) (kept best : Array Route) :
    exposed (Bgp.ribSettings (procOf P.N.routers[i.val])) kept best = best := by
  unfold exposed
  rw [if_pos (by simp [Bgp.ribSettings, h.mpE, h.mpI, Fin.getElem_fin])]

/-- The structure of a router's update. -/
theorem step_struct {i : Fin P.N.size} (h : RouterOK P i) (Y : Fin P.N.size → RouterState)
    {st : RouterState} (hs : P.N.routers[i.val].step P.N.routers (P.N.states Y) #[] = .ok st) :
    ∃ cands, P.N.routers[i.val].bgpCandidates P.N.routers (procOf P.N.routers[i.val]) (P.N.states Y) (Y i)
        (Rib.ofRoutes (Y i).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings (procOf P.N.routers[i.val])) (Rib.ofRoutes (Y i).main)
        (Y i).bgp cands).2 ∧
      st.main = mainRib (P.N.routers[i.val].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hs
  have hidx : P.N.states Y P.N.routers[i.val].index = Y i := by rw [h.index, states_fin]
  rw [hidx] at hospf hisis hbgp hstat hgens
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands (bgp_eq h) hbgp
  refine ⟨cands, hc, by rw [← hsel], ?_⟩
  have ho : ospfRes.2.2.2.2 = #[] := by
    have := h.noOspf
    unfold Router.ospfStep at hospf
    simp only [Option.isNone_iff_eq_none] at this
    simp [this, pure, Except.pure] at hospf
    cases hospf; rfl
  have hi : isisRes.2.2 = #[] := by
    have := h.noIsis
    unfold Router.isisStep at hisis
    simp only [Option.isNone_iff_eq_none] at this
    simp [this, pure, Except.pure] at hisis
    cases hisis; rfl
  have hst : stat = #[] := by
    have := h.noCond
    unfold Router.activeStatics at hstat
    simp only [Array.isEmpty_iff] at this
    simp [this, Router.collect, pure, Except.pure] at hstat
    cases hstat; rfl
  have hg : gens = #[] := by
    have := h.noGen
    unfold Router.generated at hgens
    simp [this, pure, Except.pure] at hgens
    cases hgens; rfl
  rw [hmain, ho, hi, hst, hg, bgp_eq h]
  simp only []
  rw [exposed_nomp h]
  simp

end FatTreeProof
