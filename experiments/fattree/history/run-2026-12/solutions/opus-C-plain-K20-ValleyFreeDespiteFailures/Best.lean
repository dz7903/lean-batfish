import experiments.fattree.runs.trial.Roots

/-!
# The CB-root and the CB-edges of `Qbest`
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory

section
variable (N : Network) (hN : N = network)
include hN

/-- The parts of a router's update that the CB-graph reads: the candidates of its BGP RIB, from
which it selects its best paths. -/
theorem update_parts (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands := by
  obtain ⟨p, hp, -, -⟩ := (rc N hN v).bgp
  obtain ⟨_, _, _, _, -, -, hbgp, -⟩ := step_parts hst
  rw [(rc N hN v).index, states_eq N hN Y v] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, hp, cands, hc, hres⟩

/-- The candidates of `edge0_0` for the destination are its own route. -/
theorem cands_e00 (v : Fin N.size) (hv : roleOf v = .e00) (Y : Fin N.size → RouterState)
    (x : Input) (hx : x = #[]) (hY : ∀ w : Fin N.size, Inv w (Y w)) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok cands) :
    Every (FitsP block (IfaceB .e00)) cands := by
  have hrc := rc N hN v
  have hS := inv_states N hN Y hY
  obtain ⟨p', hp', hagg, -⟩ := hrc.bgp
  rw [hp] at hp'; cases hp'
  refine bgpCandidates_fits (Pold := P v) (Pk := P) (M := fun _ _ => False) hc hrc.ann hagg
    ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v).1).1 ?_ ?_ ?_
  · intro name mech hnm pol hpol y hy hb
    have := origination N hN v p hp name mech hnm pol hpol y hy hb
    rwa [hv] at this
  · intro ip s hs; rw [hrc.ext] at hs; simp at hs
  · intro l hl _ _; exact (hrc.links l hl).2.1
  · intro l hl _ _; exact (hrc.links l hl).2.2.1
  · intro l hl k hk y hy hb
    refine (send_fits N hN v hl hk hy hb).mono fun z hz => ?_
    rw [hv] at hz; exact hz.elim
  · intro a ha; rw [hx] at ha; simp at ha
  · intro l _; exact (Every.ofKeepsP (hS l.sender).1).1
  · intro l _; exact (Every.ofKeepsP (hS l.sender).1).2.2.1

/-- **CB-root** of `edge0_0`: once its main RIB has its connected route, it selects its own
route. -/
theorem root_best_e00 (v : Fin N.size) (hv : roleOf v = .e00) (Y : Fin N.size → RouterState)
    (x : Input) (hx : x = #[]) (hY : ∀ w : Fin N.size, Inv w (Y w)) (horig : Qorig (Y v)) :
    Qbest .e00 (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq N hN v Y x hx
  rw [heq]
  obtain ⟨p, hp, cands, hc, hres⟩ := update_parts N hN v Y x hx hst
  have hfit := cands_e00 N hN v hv Y x hx hY hp hc
  have hv' := (role_e00 N hN v).mp hv
  obtain ⟨hid, hadm, hred, hind⟩ := e00_bgp N hN v hv' p hp
  have hcfg := config_eq N hN v
  rw [hv'] at hcfg
  obtain ⟨y0, hy0, hy0n, hy0b, hy0c, hy0g⟩ := horig
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp e00_pol_check
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok
    (orig_e00_some p hid hadm pol hpol y0 hy0b hy0n hy0c hy0g)
  have hexp := (rc N hN v).exportRib
  obtain ⟨c, hcm, hcn⟩ := cands_of_originated hc (name := some polNameE00)
    (mech := .redistribute) (pol := pol)
    (by rw [hcfg] at hexp ⊢; simp [bgpOrigination, hexp, hred, polNameE00])
    (by rw [hcfg]; simpa [polNameE00] using hpol) hy0 (by rw [hcfg]; exact ho)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by rw [← hres]
  rw [← hbest] at hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hbd : b.network = FatTree.dst := hbn.trans (hcn.trans hzn)
  exact ⟨b, hb, hbd, hfit b hbc (by simp [InBlock, block, hbd])⟩

end

end FatTree.Plain.K20.Sol
