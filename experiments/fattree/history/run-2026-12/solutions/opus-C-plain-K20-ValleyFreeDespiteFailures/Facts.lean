import experiments.fattree.runs.trial.Defs

/-!
# Facts about the topology and the configurations, checked by computation

None of these mentions a route that moves through the network: they are about the routers'
indices, roles, sessions and configured routes and processes.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

set_option maxRecDepth 100000

/-- The destination block. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The checks on one router. -/
def routerCheck (r : Router) (i : Nat) : Bool :=
  r.index == i && decide (i < snapshot.configs.size) &&
  r.config.hostname == (snapshot.configs[i]!).hostname &&
  uniqueHost snapshot (snapshot.configs[i]!).hostname &&
  r.base.all (fun y => !block y.network ||
    (roleOf i == .e00 && y.bgp.isNone && y.protocol == .connected && !y.generated)) &&
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.all (outsideB block ·.network) &&
  r.externalPeers.isEmpty &&
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB block ·.network) && !(Bgp.ribSettings p).multipath
    | none => false) &&
  fwdRouterB r &&
  r.bgpLinks.all (fun l =>
    decide (l.sender < network.size) &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) &&
    r.base.any (fun y => y.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !y.nonRouting) &&
    r.bgpLinks.all (fun l' => l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender))

theorem routers_check :
    (List.range network.size).all (fun i => routerCheck network.routers[i]! i) = true := by
  native_decide

theorem step_check : network.stepCheck = true := by native_decide

theorem size_eq : network.size = 500 := by native_decide

/-! The facts are stated for a network `N` equal to `network`, so that indexing its routers
never asks Lean to compute `network`. -/

theorem role_e00_check :
    (List.range network.size).all (fun i => (roleOf i == .e00) == (i == 300)) = true := by
  native_decide

theorem role_edge_check : (List.range network.size).all (fun i =>
    !(FatTree.tier (network.routers[i]!.config.hostname) == some 0) ||
      (roleOf i == .e00 || roleOf i == .e0 || roleOf i == .e)) = true := by
  native_decide

section
variable (N : Network) (hN : N = network)
include hN

theorem routers_check' :
    (List.range N.size).all (fun i => routerCheck N.routers[i]! i) = true := by
  rw [hN]; exact routers_check

theorem routerCheck_of (i : Fin N.size) : routerCheck N.routers[i] i = true := by
  rw [show N.routers[i] = N.routers[i.val]! from (getElem!_pos N.routers i.val i.isLt).symm]
  exact List.all_eq_true.mp (routers_check' N hN) i.val (List.mem_range.mpr i.isLt)

/-- `edge0_0` is router 300, the only one of role `e00`. -/
theorem role_e00 (i : Fin N.size) : roleOf i = .e00 ↔ i.val = 300 := by
  have h : (List.range N.size).all (fun i => (roleOf i == .e00) == (i == 300)) = true := by
    rw [hN]; exact role_e00_check
  have := List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
  by_cases h1 : roleOf i = .e00 <;> by_cases h2 : i.val = 300 <;> simp_all

/-- The edge routers are those of roles `e00`, `e0` and `e`. -/
theorem role_edge (i : Fin N.size) (hi : FatTree.IsEdge N i) :
    roleOf i = .e00 ∨ roleOf i = .e0 ∨ roleOf i = .e := by
  have h : (List.range N.size).all (fun i =>
      !(FatTree.tier (N.routers[i]!.config.hostname) == some 0) ||
        (roleOf i == .e00 || roleOf i == .e0 || roleOf i == .e)) = true := by
    rw [hN]; exact role_edge_check
  unfold FatTree.IsEdge FatTree.hostOf at hi
  rw [show N.routers[i] = N.routers[i.val]! from (getElem!_pos N.routers i.val i.isLt).symm] at hi
  have := List.all_eq_true.mp h i (List.mem_range.mpr i.isLt)
  rw [hi] at this
  generalize roleOf i = ρ at this ⊢
  cases ρ <;> simp_all

end

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem e00_bgp_check : (match network.routers[300]!.bgp with
    | some p => p.routerId == ⟨2886729838⟩ && p.ebgpAdminCost == 20 &&
        p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy == none
    | none => false) = true := by
  native_decide

theorem e00_bgp (N : Network) (hN : N = network) (v : Fin N.size) (hv : v.val = 300)
    (p : BgpProcess) (hp : N.routers[v].bgp = some p) :
    p.routerId = ⟨2886729838⟩ ∧ p.ebgpAdminCost = 20 ∧
      p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none := by
  rw [show N.routers[v] = N.routers[v.val]! from (getElem!_pos N.routers v.val v.isLt).symm,
    hv, hN] at hp
  have h := e00_bgp_check
  rw [hp] at h
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using h

end FatTree.Plain.K20.Sol

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

theorem e00_base_check :
    network.routers[300]!.base.any (fun y => y.network == FatTree.dst && !y.nonRouting) = true := by
  native_decide

theorem e00_base (N : Network) (hN : N = network) (v : Fin N.size) (hv : v.val = 300) :
    ∃ y ∈ N.routers[v].base, y.network = FatTree.dst ∧ y.nonRouting = false := by
  rw [show N.routers[v] = N.routers[v.val]! from (getElem!_pos N.routers v.val v.isLt).symm, hv, hN]
  have := e00_base_check
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  exact this

theorem e00_pol_check :
    ((configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome =
      true := by
  native_decide

/-- No router has a session with itself. -/
theorem self_link_check : (List.range network.size).all (fun i =>
    network.routers[i]!.bgpLinks.all (fun l => l.sender != i)) = true := by
  native_decide

theorem no_self_link (N : Network) (hN : N = network) (i : Fin N.size) :
    ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val := by
  rw [show N.routers[i] = N.routers[i.val]! from (getElem!_pos N.routers i.val i.isLt).symm]
  have hi := i.isLt
  generalize i.val = j at hi ⊢
  have h : (List.range N.size).all (fun i =>
      N.routers[i]!.bgpLinks.all (fun l => l.sender != i)) = true := by
    rw [hN]; exact self_link_check
  have := List.all_eq_true.mp h j (List.mem_range.mpr hi)
  intro l hl
  have := Array.all_eq_true'.mp this l hl
  simpa using this

end FatTree.Plain.K20.Sol
