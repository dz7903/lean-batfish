import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions about routes, by the SMT solver

* the links keep routes within the interfaces (`keep_vc`, `main_vc`) and deliver a shortest
  route along the links that go one step further from `edge0_0` (`deliver_vc`): `link_classes`;
* shortest routes win the selection (`dom_*`): `dominates_vc`;
* `edge0_0`'s redistribution keeps its interface and originates `dst` (`red_fits`, `red_some`):
  `route_vc`, on its redistribution policy, which is the snapshot's (`red_policy`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option maxHeartbeats 0 in
set_option crush.timeout 100 in
link_classes keep_vc : keepTable unfolding [Iface, Exportable, Role.d, Role.short, Route.asPath,
  Option.getD_some, Option.getD_none, Option.map_some, Option.map_none, Option.isSome_some,
  Option.isSome_none]

set_option maxHeartbeats 0 in
set_option crush.timeout 100 in
link_classes main_vc : mainTable unfolding [Iface, Exportable, Role.d, Role.short, Route.asPath,
  Option.getD_some, Option.getD_none, Option.map_some, Option.map_none, Option.isSome_some,
  Option.isSome_none]

set_option maxHeartbeats 0 in
set_option crush.backend "cvc5" in
set_option crush.timeout 100 in
link_classes deliver_vc : deliverTable unfolding [Iface, Exportable, Role.d, Role.short,
  Route.asPath, Option.getD_some, Option.getD_none, Option.map_some, Option.map_none,
  Option.isSome_some, Option.isSome_none]

/-! ## Selection -/

/-- The shortest routes of a role. -/
def Short (ρ : Role) (r : Route) : Prop := r.asPath.length = ρ.d

theorem dom_a0 : Dominates (Iface .a0) (Short .a0) := by
  dominates_vc [Short, Iface, Exportable, Role.d, Role.short, Route.asPath, Option.getD_some,
    Option.getD_none, Option.map_some, Option.map_none]
theorem dom_e0 : Dominates (Iface .e0) (Short .e0) := by
  dominates_vc [Short, Iface, Exportable, Role.d, Role.short, Route.asPath, Option.getD_some,
    Option.getD_none, Option.map_some, Option.map_none]
theorem dom_core : Dominates (Iface .core) (Short .core) := by
  dominates_vc [Short, Iface, Exportable, Role.d, Role.short, Route.asPath, Option.getD_some,
    Option.getD_none, Option.map_some, Option.map_none]
theorem dom_aP : Dominates (Iface .aP) (Short .aP) := by
  dominates_vc [Short, Iface, Exportable, Role.d, Role.short, Route.asPath, Option.getD_some,
    Option.getD_none, Option.map_some, Option.map_none]
theorem dom_eP : Dominates (Iface .eP) (Short .eP) := by
  dominates_vc [Short, Iface, Exportable, Role.d, Role.short, Route.asPath, Option.getD_some,
    Option.getD_none, Option.map_some, Option.map_none]

/-! ## Redistribution at `edge0_0` -/

/-- The redistribution policy of `edge0_0`, as its configuration has it. -/
def redPol : RoutingPolicy :=
  { name := "~BGP_REDISTRIBUTION_POLICY:default~",
    statements :=
      #[Statement.setWeight 32768,
        Statement.ifThen
          (BooleanExpr.conjunction
            #[BooleanExpr.matchPrefixSet
                (PrefixSetExpr.explicit
                  #[{ «prefix» := { addr := { bits := 2886729838 }, len := 32 },
                      lengthRange := { lo := 32, hi := 32 } }]),
              (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
          #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
        Statement.ifThen
          (BooleanExpr.conjunction
            #[BooleanExpr.matchPrefixSet
                (PrefixSetExpr.explicit
                  #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 },
                      lengthRange := { lo := 24, hi := 24 } }]),
              (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
          #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
        Statement.static StaticStatementType.exitReject] }

theorem size_eq : network.size = 500 := by native_decide

/-- `edge0_0`'s redistribution policy, read from the snapshot. -/
theorem red_policy :
    (network.routers[300]!).config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some redPol := by
  rw [getElem!_pos network.routers 300 (by native_decide)]
  have hcfg : (network.routers[300]'(by native_decide)).config =
      snapshot.configs[300]'(by native_decide) := by
    apply config_eq_of_hostname snapshot
      (config_mem_of_ofSnapshot snapshot (m := _) ⟨300, by native_decide⟩)
    · native_decide
    · native_decide
  have hpol : (snapshot.configs[300]'(by native_decide)).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some redPol := by
    rfl
  rw [hcfg]; exact hpol

theorem red_fits (c : Configuration) (hc : Policy.useOutputAttributesFor c = false) (p : BgpProcess)
    (x : Route) (hx : Iface .e00 x) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute c p redPol .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e00 z ∧ z.bgp.isSome = true) (fun _ => True) := by
  route_cases x
  all_goals simp only [Iface, Exportable, Route.asPath, Option.getD_some, Option.getD_none,
    Option.map_some, Option.map_none] at hx hn ⊢
  all_goals route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, redPol, hc, Option.map_some,
    Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_some]
  all_goals try simp only [Option.isSome_some, and_true, true_and]
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

theorem red_some (c : Configuration) (hc : Policy.useOutputAttributesFor c = false) (p : BgpProcess)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute c p redPol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  route_cases x
  all_goals simp only [reduceCtorEq] at hb hn hp ⊢
  all_goals route_vc [Bgp.redistribute, Bgp.fromMainRib, redPol, hc, Option.map_some,
    Option.map_none, Option.getD_some, Option.getD_none, Option.isSome_none, Bool.false_and]

end FatTree.Plain.K20.Sol
