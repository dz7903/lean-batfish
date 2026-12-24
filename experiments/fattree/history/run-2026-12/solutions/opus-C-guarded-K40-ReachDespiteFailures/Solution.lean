import Crush.Frontend.Tactic
import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Tables

/-!
# RF for the fat tree with 40 pods, policy `guarded`

The CB-graph of `experiments.fattree.runs.trial.Proof` (`FatTree.Trial.graph`), instantiated on
the network: its checks by computation (structure and configuration literals only), the links'
verification conditions by the SMT solver (`Tables`), edge0_0's redistribution by the solver
(`route_vc`), and 20 link-disjoint chains to every edge router (a certificate checked by
`native_decide`), so that any 19 failed links leave one of them.
-/

namespace FatTree.Guarded.K40

open LeanBatfish LeanBatfish.Model

section
open LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt FatTree.Trial Std.WP

set_option maxRecDepth 1000000

/-- The index of edge0_0, among the routers and among the snapshot's configurations. -/
def e0 : Nat := 1200

theorem e0lt : e0 < network.size := by native_decide
theorem hj0 : 1200 < snapshot.configs.size := by native_decide
theorem hu0 : uniqueHost snapshot snapshot.configs[1200]!.hostname = true := by native_decide
theorem hname0 :
    (network.routers[e0]?.map (·.config.hostname)) = some snapshot.configs[1200]!.hostname := by
  native_decide

/-- edge0_0's redistribution of its connected route, by the solver on its configuration. -/
theorem redist_lit (p : BgpProcess) (mech : OriginMechanism) (x : Route) (hx : Iface .e0 x)
    (hn : x.network = FatTree.dst) (hb : x.bgp = none) :
    Triple (Bgp.redistribute snapshot.configs[1200]! p
      (snapshot.configs[1200]!.routingPolicies.find? redistName).get! mech x)
      True (fun o => ∃ y, o = some y ∧ Iface .e0 y) (fun _ => False) := by
  simp only [Iface, hb] at hx
  obtain ⟨hg, hm, hp⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hb hg hm hp hn
  subst hb hg hm hp hn
  route_vc [Bgp.redistribute, Bgp.fromMainRib, redistName, Iface, NoStop, DOWN, Route.isBgpRoute,
    Route.asPath, Route.communities, Option.isSome_none, Option.map_some, Option.getD_some]

/-- The structural checks of every router. -/
def allRouters : Bool :=
  (List.range network.size).all fun i => routerB network e0 i network.routers[i]!

theorem facts : Facts network e0 where
  step := by native_decide
  routers := routers_of_all (by native_decide : allRouters = true)
  e0lt := e0lt
  e0role := by native_decide
  redistPol := by native_decide
  fits := fitsT_ok
  deliver := deliverT_ok
  redist h p mech x hx hn hb pol hpol := by
    rw [config_of_host (N := network) rfl h hj0 hu0 hname0] at hpol ⊢
    have := redist_lit p mech x hx hn hb
    rwa [hpol] at this

/-- The position of each CB-edge, by its routers. -/
def edgeIndex : Std.HashMap (Nat × Nat) Nat :=
  (edges network).zipIdx.foldl (fun m (e, j) => m.insert (e.src.val, e.dst.val) j) {}

/-- The sources of the CB-edges into each router. -/
def inbound : Std.HashMap Nat (Array Nat) :=
  (edges network).foldl (fun m e => m.alter e.dst.val fun o => some ((o.getD #[]).push e.src.val)) {}

/-- The chains to edge router `v`, one through each aggregation router of its pod: from
edge0_0 down to `v` through the aggregation router of pod 0 and a core of the same plane. For
edge0_0, its own root (no link). Not trusted: `chainsOk` checks them. -/
def chainsFor (idx : Std.HashMap (Nat × Nat) Nat) (inb : Std.HashMap Nat (Array Nat)) (v : Nat) :
    List IndexedCBGraph.Chain :=
  let root := network.size + 1
  if v = e0 then List.replicate 20 { root, edges := [] }
  else (inb.getD v #[]).toList.filterMap fun a =>
    if roleOf network a == .a0 then do
      some { root, edges := [← idx[(e0, a)]?, ← idx[(a, v)]?] }
    else do
      let c ← (inb.getD a #[]).find? (roleOf network · == .c)
      let a' ← (inb.getD c #[]).find? (roleOf network · == .a0)
      some { root, edges := [← idx[(e0, a')]?, ← idx[(a', c)]?, ← idx[(c, a)]?, ← idx[(a, v)]?] }

/-- The certificate: 20 link-disjoint chains to each target. -/
def cert (f : Fin network.size × Pr) : List IndexedCBGraph.Chain :=
  chainsFor edgeIndex inbound f.1

/-- The certificate's check. -/
def certOk : Bool :=
  let idx := edgeIndex
  let inb := inbound
  (targets network).all fun f =>
    IndexedCBGraph.chainsOk (roots network e0) (edges network) 19 f.1 f.2 (chainsFor idx inb f.1)

theorem certOk_eq : certOk = true := by native_decide

end

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  have hc := certOk_eq
  simp only [certOk, List.all_eq_true] at hc
  exact FatTree.Trial.reach_of_facts facts F hF 19 hk cert hc

end FatTree.Guarded.K40
