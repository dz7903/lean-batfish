import experiments.fattree.runs.trial.Defs

/-! # What `edge0_0` originates for the destination -/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP


/-- `edge0_0`'s redistribution policy, from its configuration: its `network` statements. -/
def polLit : RoutingPolicy :=
  { name := "~BGP_REDISTRIBUTION_POLICY:default~",
    statements :=
    #[Statement.setWeight 32768,
      Statement.ifThen
        (BooleanExpr.conjunction
          #[BooleanExpr.matchPrefixSet
              (PrefixSetExpr.explicit
                #[{ «prefix» := { addr := { bits := 2886729770 }, len := 32 },
                    lengthRange := { lo := 32, hi := 32 } }]),
            BooleanExpr.not
              (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp])])
        #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
      Statement.ifThen
        (BooleanExpr.conjunction
          #[BooleanExpr.matchPrefixSet
              (PrefixSetExpr.explicit
                #[{ «prefix» := { addr := { bits := 167772160 }, len := 24 }, lengthRange := { lo := 24, hi := 24 } }]),
            BooleanExpr.not
              (BooleanExpr.matchProtocol #[RoutingProtocol.aggregate, RoutingProtocol.bgp, RoutingProtocol.ibgp])])
        #[Statement.setOrigin OriginType.igp, Statement.static StaticStatementType.exitAccept] #[],
      Statement.static StaticStatementType.exitReject] }

set_option maxRecDepth 200000 in
theorem polE00_eq : (configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~"
    = some polLit := by rfl

theorem useOutput_e00 : Policy.useOutputAttributesFor (configAt snapshot 108) = false := by
  native_decide

-- **Origination at `edge0_0`**: redistributing a route for the destination that is not a BGP
-- route, through the policy of `edge0_0`, gives a route of its interface.
set_option maxHeartbeats 0 in
theorem origin_vc (c : Configuration) (p : BgpProcess) (huo : Policy.useOutputAttributesFor c = false)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none)
    (hg : x.generated = false) (hm : x.metric = 0) :
    Triple (Bgp.redistribute c p polLit .redistribute x) True
      (fun o => ∀ z, o = some z → Iface .e00 z ∧ ∃ a, z.bgp = some a ∧ a.receivedFrom = .self)
      (fun _ => True) := by
  simp only [Bgp.redistribute, huo]
  route_vc_prepare [polLit, Iface, Bgp.fromMainRib]
  all_goals (try assumption)
  all_goals (try (dsimp only; simp only [LeanBatfish.CommunitySet.contains_empty]; done))
  all_goals (try (left; exact ⟨rfl, rfl, rfl, rfl⟩))
  all_goals (try (left; refine ⟨rfl, rfl, rfl, ?_⟩; simp_all))
  all_goals (try (left; exact ⟨rfl, rfl, rfl⟩))
  all_goals crush

end FatTree.Plain.K12.Proof

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
theorem dst_mem : PrefixSpace.containsPrefix
    ⟨[{ «prefix» := { addr := { bits := 167772160 }, len := 24 }, lengthRange := { lo := 24, hi := 24 } }]⟩
    FatTree.dst = true := by native_decide

/-- Redistributing `edge0_0`'s connected route for the destination gives a route. -/
theorem origin_some (c : Configuration) (p : BgpProcess)
    (huo : Policy.useOutputAttributesFor c = false)
    (x : Route) (hn : x.network = FatTree.dst) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute c p polLit .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  simp only [Bgp.redistribute, huo]
  route_vc_prepare [polLit, Bgp.fromMainRib]
  all_goals (try assumption)
  all_goals (try (simp_all; done))
  all_goals (rw [hn] at *; simp only [dst_mem, not_true_eq_false] at *)

end FatTree.Plain.K12.Proof
