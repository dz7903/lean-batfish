import experiments.fattree.runs.trial.Facts

/-!
# What `edge0_0` originates

`edge0_0`'s redistribution policy (Batfish's translation of its `network` statements), as a
literal, read off the snapshot by `rfl`; and two conditions on the redistribution of a
route for the destination through it, proved by `route_vc`: what it gives fits `edge0_0`'s
interface, and the connected subnet gives a route.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

attribute [local irreducible] network

theorem net_cfg_mem : ∀ i : Fin network.size, network.routers[i].config ∈ snapshot.configs := by
  unfold network
  exact config_mem_of_ofSnapshot snapshot

/-- `edge0_0`'s redistribution policy. -/
def e00Redist : RoutingPolicy :=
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
                  #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 },
                      lengthRange := { lo := 24, hi := 24 } }]),
              (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
          #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
        Statement.static StaticStatementType.exitReject] }

set_option maxRecDepth 100000 in
theorem e00pol (h : 108 < snapshot.configs.size) :
    (snapshot.configs[108]'h).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some e00Redist := rfl

theorem snapshot_size : 108 < snapshot.configs.size := by native_decide

theorem e00_unique : (snapshot.configs[108]?).map (fun c => uniqueHost snapshot c.hostname) = some true := by
  native_decide

theorem e00_host : (network.routers[108]?).map (·.config.hostname) =
    (snapshot.configs[108]?).map (·.hostname) := by
  native_decide

theorem config_eq_108 (R : Array Router) (hR : ∀ i : Fin R.size, R[i].config ∈ snapshot.configs)
    (h : 108 < R.size) (hj : 108 < snapshot.configs.size)
    (hu : (snapshot.configs[108]?).map (fun c => uniqueHost snapshot c.hostname) = some true)
    (hn : (R[108]?).map (·.config.hostname) = (snapshot.configs[108]?).map (·.hostname)) :
    (R[108]'h).config = snapshot.configs[108]'hj := by
  have hc := hR ⟨108, h⟩
  simp only [Fin.getElem_fin] at hc
  rw [Array.getElem?_eq_getElem hj] at hu hn
  rw [Array.getElem?_eq_getElem h] at hn
  simp only [Option.map_some, Option.some.injEq] at hu hn
  exact config_eq_of_hostname snapshot hc hj hu hn

theorem e00_find (h : 108 < network.size) :
    (network.routers[108]'h).config.routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some e00Redist := by
  rw [config_eq_108 network.routers net_cfg_mem h
    snapshot_size e00_unique e00_host]
  exact e00pol snapshot_size

theorem e00_redist_fits (c : Configuration) (p : BgpProcess) (x : Route)
    (hx : Iface .e00 x) (hb : x.bgp = none) (hin : x.network = FatTree.dst) :
    Triple (Bgp.redistribute c p e00Redist .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e00 z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hb
  simp only [Iface, Clean, down] at hx hin ⊢
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, e00Redist, FatTree.dst, Route.isBgpRoute, Option.isSome_none, Bool.false_and]
  all_goals first | rfl | exact ⟨_, rfl⟩ | (simp [CommunitySet.contains]; done) | crush

theorem e00_redist_some (c : Configuration) (p : BgpProcess) (x : Route)
    (hb : x.bgp = none) (hin : x.network = FatTree.dst) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute c p e00Redist .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  subst hb
  simp only at hin hp
  subst hp
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, e00Redist, FatTree.dst, Route.isBgpRoute, Option.isSome_none, Bool.false_and]
  all_goals first | rfl | exact ⟨_, rfl⟩ | (simp [CommunitySet.contains]; done) | crush
end FatTree.Open.K12.Trial
