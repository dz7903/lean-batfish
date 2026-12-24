import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.K40Base

/-!
# `edge0_0`'s redistribution in the fat tree with 40 pods

`edge0_0`'s configuration is the snapshot's (`config_eq_of_hostname`), a literal term, on which
`route_vc` runs the redistribution policy for a symbolic route and the SMT solver proves its
conditions. The policy names of its BGP process are configuration literals, checked by
computation.
-/

set_option maxRecDepth 100000

namespace FatTree.Guarded.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree.GuardedProof Std.WP

theorem cfg_lt : 1200 < snapshot.configs.size := by native_decide

theorem e00_mem : (routerAt network k0).config ∈ snapshot.configs :=
  config_mem_of_ofSnapshot snapshot k0

theorem e00_unique : uniqueHost snapshot (snapshot.configs[1200]'cfg_lt).hostname = true := by
  native_decide

theorem e00_host :
    (routerAt network k0).config.hostname = (snapshot.configs[1200]'cfg_lt).hostname := by
  native_decide

/-- `edge0_0`'s configuration is the snapshot's, a literal. -/
theorem e00_cfg : (routerAt network k0).config = snapshot.configs[1200]'cfg_lt :=
  config_eq_of_hostname snapshot e00_mem cfg_lt e00_unique e00_host

theorem e00_rp : (routerAt network k0).bgp.map (·.redistributionPolicy) =
    some (some "~BGP_REDISTRIBUTION_POLICY:default~") := by native_decide

theorem e00_np : (routerAt network k0).bgp.map (·.independentNetworkPolicy) = some none := by
  native_decide

set_option maxHeartbeats 0 in
/-- What `edge0_0` redistributes is within its interface. -/
theorem e00_keeps : OrigKeeps network k0 := by
  unfold OrigKeeps
  simp only [routerAt_eq]
  intro p hp
  have h1 := e00_rp; have h2 := e00_np
  rw [hp] at h1 h2
  simp only [Option.map_some, Option.some.injEq] at h1 h2
  rw [e00_cfg]; clear hp
  intro name mech hm pol hpol x hx hnet
  simp only [bgpOrigination, h1, h2, LeanBatfish.Smt.reduceClosed] at hm
  simp only [ite_true, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Option.bind_some, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
    subst hpol
    obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
    simp only at hx hnet
    subst hx hnet
    route_vc [Bgp.redistribute, Bgp.fromMainRib, Iface, IfaceA, down, Clean, Bgp.noAdvertise,
      Bgp.noExport]
  · simp at hpol

set_option maxHeartbeats 0 in
/-- `edge0_0` redistributes its connected route for the destination. -/
theorem e00_some : OrigSome network k0 := by
  unfold OrigSome
  simp only [routerAt_eq]
  intro p hp
  have h1 := e00_rp
  rw [hp] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  rw [e00_cfg, h1]
  clear hp
  simp only [Option.bind_some, LeanBatfish.Smt.reduceClosed, Option.some.injEq, exists_eq_left']
  intro x hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  obtain ⟨hnet, hb, hpr, hg⟩ := hx
  simp only at hnet hb hpr hg
  subst hnet hb hpr hg
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib]
  all_goals first | (simp_all; done) | (add_path_facts; path_lengths; crush)

end FatTree.Guarded.K40.Proof
