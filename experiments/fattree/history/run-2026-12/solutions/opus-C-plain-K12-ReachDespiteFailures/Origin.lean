import experiments.fattree.runs.trial.Updates

/-!
# The origin: its redistribution of the destination, by the SMT solver
-/
namespace FatTree.Plain.K12.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP
set_option maxRecDepth 100000
def redistPol : RoutingPolicy :=
{ name := "~BGP_REDISTRIBUTION_POLICY:default~",
  statements :=
    #[Statement.setWeight 32768,
      Statement.ifThen
        (BooleanExpr.conjunction
          #[BooleanExpr.matchPrefixSet
              (PrefixSetExpr.explicit
                #[{ «prefix» := { addr := { bits := 2886729770 }, len := 32 },
                    lengthRange := { lo := 32, hi := 32 } }]),
            (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
        #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
      Statement.ifThen
        (BooleanExpr.conjunction
          #[BooleanExpr.matchPrefixSet
              (PrefixSetExpr.explicit
                #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 }, lengthRange := { lo := 24, hi := 24 } }]),
            (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
        #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
      Statement.static StaticStatementType.exitReject] }

theorem snap_size : 108 < snapshot.configs.size := by native_decide
theorem snap_unique : uniqueHost snapshot (snapshot.configs[108]'snap_size).hostname = true := by
  native_decide
theorem e00_host : (network.routers[e00]!).config.hostname = (snapshot.configs[108]'snap_size).hostname := by
  native_decide

theorem cfg_e00_snap : (network.routers[e00]!).config = snapshot.configs[108]'snap_size := by
  have hlt : e00 < network.size := e00_lt
  have hc : (network.routers[e00]!).config ∈ snapshot.configs := by
    have := config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨e00, hlt⟩
    rw [getElem!_pos network.routers e00 hlt]
    exact this
  exact config_eq_of_hostname snapshot hc snap_size snap_unique e00_host

theorem redistPol_eq : (network.routers[e00]!).config.routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some redistPol := by
  rw [cfg_e00_snap]; rfl

theorem redistName_e00 : (network.routers[e00]!).bgp.map (·.redistributionPolicy) =
    some (some "~BGP_REDISTRIBUTION_POLICY:default~") := by native_decide

theorem useOut_e00 : Policy.useOutputAttributesFor (network.routers[e00]!).config = false := by
  native_decide

set_option maxHeartbeats 0 in
/-- What the origin redistributes for the destination is a local route with an empty AS path. -/
theorem redist_vc (p : BgpProcess) (x : Route) (hxn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hg : x.generated = false) :
    Triple (Bgp.redistribute (network.routers[e00]!).config p redistPol .redistribute x) True
      (fun o => ∀ z, o = some z → IfaceB 0 z ∧
        ∃ a, z.bgp = some a ∧ a.receivedFrom = .self ∧ a.asPath.length = 0)
      (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hxn hb hg
  subst hxn hb hg
  simp only [redistPol, useOut_e00, Bgp.redistribute]
  route_vc [IfaceB, Bgp.fromMainRib]

set_option maxHeartbeats 0 in
/-- The origin redistributes its connected route for the destination. -/
theorem redist_some (p : BgpProcess) (x : Route) (hxn : x.network = FatTree.dst)
    (hb : x.bgp = none) (hg : x.generated = false) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (network.routers[e00]!).config p redistPol .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hxn hb hg hp
  subst hxn hb hg hp
  simp only [redistPol, useOut_e00, Bgp.redistribute, Route.isBgpRoute, Option.isSome_none,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  route_vc [Bgp.fromMainRib]

end FatTree.Plain.K12.Sol
