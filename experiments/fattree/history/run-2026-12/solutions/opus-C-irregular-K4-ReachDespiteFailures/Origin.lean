import experiments.fattree.runs.trial.Facts

/-!
# What edge0_0 originates

Its BGP process redistributes its main RIB by the policy `redistPol` (`~BGP_REDISTRIBUTION_POLICY`),
which accepts its connected route for `dst`. The policy is checked against the snapshot's
configuration of edge0_0 by `rfl`, and the routes it gives are described by triples that
`route_vc` proves.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- edge0_0's redistribution policy. -/
def redistPol : RoutingPolicy :=
  { name := "~BGP_REDISTRIBUTION_POLICY:default~",
    statements :=
      #[Statement.setWeight 32768,
        Statement.ifThen
          (BooleanExpr.conjunction
            #[BooleanExpr.matchPrefixSet
                (PrefixSetExpr.explicit
                  #[{ «prefix» := { addr := { bits := 2886729734 }, len := 32 },
                      lengthRange := { lo := 32, hi := 32 } }]),
              (BooleanExpr.matchProtocol
                #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
          #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
        Statement.ifThen
          (BooleanExpr.conjunction
            #[BooleanExpr.matchPrefixSet
                (PrefixSetExpr.explicit
                  #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 },
                      lengthRange := { lo := 24, hi := 24 } }]),
              (BooleanExpr.matchProtocol
                #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp]).not])
          #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
        Statement.static StaticStatementType.exitReject] }

theorem snap12 : 12 < snapshot.configs.size := by native_decide

theorem config_12 (v : Fin network.size) (hv : v.val = 12) :
    network.routers[v].config = snapshot.configs[12]'snap12 := by
  refine config_eq_of_hostname snapshot (config_mem_of_ofSnapshot snapshot v) snap12
    hostname_12.1 ?_
  have h := originChk_ok v hv
  simp only [originChk, Bool.and_eq_true, beq_iff_eq] at h
  rw [hostname_12.2]
  exact h.1.1.1

theorem find_12 : (snapshot.configs[12]'snap12).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some redistPol := rfl

theorem fmt_12 : Policy.useOutputAttributesFor (snapshot.configs[12]'snap12) = false := by
  decide +kernel

/-- What edge0_0 originates for `dst`: a BGP route with an empty path and none of the
communities that matter. -/
def Originated (y : Route) : Prop :=
  IsBgp y ∧ y.asPath.render = "" ∧ y.communities.contains down = false ∧ Clean y

theorem redist_fits (c : Configuration) (hc : Policy.useOutputAttributesFor c = false)
    (p : BgpProcess) (x : Route) (hn : x.network = dst) :
    Triple (Bgp.redistribute c p redistPol .redistribute x) True
      (fun o => ∀ y, o = some y → Originated y) (fun _ => True) := by
  route_vc_prepare [Bgp.redistribute, redistPol, Bgp.fromMainRib, Originated, IsBgp,
    Route.asPath, Route.communities, Clean, down, hc, hn, dst, Option.map_some,
    Option.isSome_some, Option.getD_some]
  all_goals (try simp only [Option.isSome_some])
  all_goals add_path_facts
  all_goals crush

theorem redist_delivers (c : Configuration) (hc : Policy.useOutputAttributesFor c = false)
    (p : BgpProcess) (x : Route) (hn : x.network = dst) (hb : x.bgp = none)
    (hg : x.generated = false) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute c p redistPol .redistribute x) True
      (fun o => ∃ y, o = some y) (fun _ => False) := by
  route_vc_prepare [Bgp.redistribute, redistPol, Bgp.fromMainRib, Route.isBgpRoute, hb, hg, hp,
    hc, hn, dst, Option.map_some, Option.isSome_some, Option.getD_some]
  all_goals (try simp only [Option.isSome_some])
  all_goals (try simp only [Option.isSome_none, Bool.false_eq_true] at *)
  all_goals first | exact ⟨_, rfl⟩ | crush

end FatTree.Irregular.K4.Sol
