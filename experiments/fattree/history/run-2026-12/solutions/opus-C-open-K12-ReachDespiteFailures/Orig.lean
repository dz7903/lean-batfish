import experiments.fattree.runs.trial.Facts

/-!
# What `edge0_0` originates

`edge0_0`'s configuration is the snapshot's (`e00_config`), a literal term, so the solver can
run its redistribution policy on a symbolic route: its connected route for the destination
becomes a BGP route of its interface (`redist_e00`).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
/-- Redistributing the connected route of `edge0_0` for the destination gives a BGP route of
its interface, for the destination. -/
theorem redist_e00 (p : BgpProcess) (hrid : p.routerId = ⟨2886729770⟩)
    (hadm : p.ebgpAdminCost = 20) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[108]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some pol)
    (x : Route) (hx : MainIface x) (hnet : x.network = dst) :
    Triple (Bgp.redistribute (snapshot.configs[108]!) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst ∧ BgpIface .e00 z) (fun _ => False) := by
  obtain ⟨hb, hp, hg⟩ := hx
  simp only [reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨network, nextHop, protocol, admin, metric, tag, nonRouting, nonForwarding, recursive,
    spl, bgp, omt, ospf, generated, isis⟩ := x
  simp only at hb hp hg hnet
  subst hb hp hg hnet
  route_vc [Bgp.redistribute, Bgp.fromMainRib, BgpIface, AttrOk, Wellknown, down, hrid, hadm,
    Route.isBgpRoute, Option.isSome_none, Bool.false_eq_true]

theorem network_eq : network = Network.ofSnapshot snapshot (fun _ => true) := rfl

attribute [local irreducible] FatTree.Open.K12.network

/-- `edge0_0`'s configuration is the snapshot's. -/
theorem e00_config : (network.routers[108]!).config = snapshot.configs[108]! := by
  have hok := e00Ok_eq
  simp only [e00Ok, Bool.and_eq_true, beq_iff_eq] at hok
  have hj := configs_size
  have hmem : (network.routers[108]'size_gt).config ∈ snapshot.configs := by
    have := config_mem_of_ofSnapshot (s := snapshot) (m := fun _ => true)
      ⟨108, by rw [← network_eq]; exact size_gt⟩
    simp only [Fin.getElem_fin] at this
    simp only [network_eq]
    exact this
  have h1 := hok.1.1.2
  rw [getElem!_pos network.routers 108 size_gt] at h1
  have := config_eq_of_hostname snapshot hmem hj
    (by rw [← getElem!_pos snapshot.configs 108 hj]; exact hok.1.2)
    (by rw [← getElem!_pos snapshot.configs 108 hj]; exact h1)
  rw [getElem!_pos network.routers 108 size_gt, getElem!_pos snapshot.configs 108 hj]
  exact this

theorem e00_pol : ∃ pol, (snapshot.configs[108]!).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some pol :=
  Option.isSome_iff_exists.mp (by native_decide)

end FatTree.Open.K12.Trial
