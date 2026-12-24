import experiments.fattree.runs.trial.Inv

/-!
# One update of a router of the fat tree
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Plain.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem step_struct (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (st : RouterState)
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) ∧
      (Bgp.ribSettings p).multipath = false := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  have hs := struct_facts v
  obtain ⟨p, hp, -, -, hm1, hm2, -⟩ := bgp_facts v
  have hidx := index_eq v
  rw [hidx, states_eq] at hbgp hstat hgens hospf hisis
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hc, hsel, ?_, by simp [Bgp.ribSettings, hm1, hm2]⟩
  have h1 : ospfRes.2.2.2.2 = #[] := by
    have : network.routers[v].ospf = none := hs.1
    unfold Router.ospfStep at hospf
    simp only [this] at hospf
    cases hospf; rfl
  have h2 : isisRes.2.2 = #[] := by
    have : network.routers[v].isis = none := hs.2.1
    unfold Router.isisStep at hisis
    simp only [this] at hisis
    cases hisis; rfl
  have h3 : stat = #[] := by
    have : network.routers[v].conditionalStatics = #[] := hs.2.2.2.2.1
    unfold Router.activeStatics at hstat
    simp only [this] at hstat
    cases hstat; rfl
  have h4 : gens = #[] := by
    have : network.routers[v].vrf.generatedRoutes = #[] := hs.2.2.2.2.2.1
    unfold Router.generated at hgens
    simp only [this] at hgens
    cases hgens; rfl
  rw [hmain, h1, h2, h3, h4, hp]
  simp [exposed, Bgp.ribSettings, hm1, hm2]

end FatTree.Plain.K12.Sol
