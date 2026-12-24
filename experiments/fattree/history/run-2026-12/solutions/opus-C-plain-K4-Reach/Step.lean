import experiments.fattree.runs.trial.Origin

/-!
# What one update of a router of this network is made of

No OSPF, no IS-IS, no static or generated routes: the main RIB is made of the base routes and
the BGP best paths.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem step_shape (i : Fin network.size) {X : Nat → RouterState} {st : RouterState}
    (h : network.routers[i].step network.routers X #[] = .ok st) :
    ∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      network.routers[i].bgpStep network.routers X (X i) (Rib.ofRoutes (X i).main) #[] =
        .ok (st.bgp, st.bgpBest) ∧
      st.main = mainRib (network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have higp := of_allRouters chk_igp i
  have hemp := of_allRouters chk_empty i
  have hbgpc := of_allRouters chk_bgp i
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at higp hemp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  rw [index_eq] at hospf hisis hbgp hstat hgens
  cases hp : network.routers[i].bgp with
  | none => rw [hp] at hbgpc; cases hbgpc
  | some p =>
    rw [hp] at hbgpc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hbgpc
    refine ⟨p, rfl, hbgpc.2, hbgp, ?_⟩
    have hs : stat = #[] := by
      unfold Router.activeStatics at hstat
      rw [hemp.1.1.1.1.1] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      exact hstat
    have hg : gens = #[] := by
      unfold Router.generated at hgens
      simp only [Array.isEmpty_iff, hemp.1.1.1.1.2, ite_true] at hgens
      simp [pure, Except.pure] at hgens
      exact hgens
    have ho : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hospf
      split at hospf
      · rename_i heq; rw [higp.1.1.1] at heq; cases heq
      · simp [pure, Except.pure] at hospf; simp [← hospf]
    have hi : isisRes.2.2 = #[] := by
      unfold Router.isisStep at hisis
      split at hisis
      · rename_i heq; rw [higp.1.1.2] at heq; cases heq
      · simp [pure, Except.pure] at hisis; simp [← hisis]
    rw [hmain, hs, hg, ho, hi, hp]
    simp [exposed, hbgpc.2]

end FatTree.Plain.K4.Sol
