import experiments.fattree.runs.trial.Reduce

/-! # The computed checks, by evaluation -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network

def baseCheck : Bool :=
  (List.finRange n).all fun v => network.routers[v].base.all fun b =>
    fabricBlocks.any fun q => q.containsPrefix b.network

def routerChecks : Bool :=
  (List.finRange n).all fun v =>
    fwdRouterB network.routers[v] && network.routers[v].bgp.isSome &&
    network.routers[v].index == v.val &&
    network.routers[v].bgp.all (fun bp => !(Bgp.ribSettings bp).multipath)

theorem stepCheck_eq : stepCheck' network = true := by native_decide
theorem connCheck_eq : connCheck network = true := by native_decide
theorem baseCheck_eq : baseCheck = true := by native_decide
theorem routerChecks_eq : routerChecks = true := by native_decide

theorem fwd_all (v : Fin n) : fwdRouterB network.routers[v] = true := by
  have := List.all_eq_true.mp routerChecks_eq v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at this
  exact this.1.1.1

theorem bgp_all (v : Fin n) : network.routers[v].bgp.isSome = true := by
  have := List.all_eq_true.mp routerChecks_eq v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at this
  exact this.1.1.2

theorem index_all (v : Fin n) : network.routers[v].index = v.val := by
  have := List.all_eq_true.mp routerChecks_eq v (List.mem_finRange v)
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.2

theorem mp_of {r : Router} {bp : BgpProcess} (hbp : r.bgp = some bp)
    (h : r.bgp.all (fun bp => !(Bgp.ribSettings bp).multipath) = true) : (Bgp.ribSettings bp).multipath = false := by
  rw [hbp] at h; simpa using h

theorem mp_all (v : Fin n) (bp : BgpProcess) (hbp : network.routers[v].bgp = some bp) :
    (Bgp.ribSettings bp).multipath = false := by
  have := List.all_eq_true.mp routerChecks_eq v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at this
  exact mp_of hbp this.2

theorem base_ok (p : Prefix) (hp : External p) : BaseOk network p := by
  intro v b hb hbp
  have := List.all_eq_true.mp baseCheck_eq v (List.mem_finRange v)
  have := Array.all_eq_true'.mp this b hb
  obtain ⟨q, hq, hqc⟩ := List.any_eq_true.mp this
  rw [hbp] at hqc
  rw [hp q hq] at hqc
  cases hqc

theorem checks (p : Prefix) (hp : External p) : Checks p :=
  ⟨stepCheck_eq, fwd_all, connCheck_eq, bgp_all, index_all, mp_all, base_ok p hp⟩

end FatTree.Exits.K40.Trial
