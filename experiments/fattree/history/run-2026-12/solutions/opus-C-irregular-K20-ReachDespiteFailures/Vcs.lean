import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions, proved by the SMT solver

* `keep_vc`: every BGP link keeps the routes within the receiver's interface
  (`keepTable`);
* `deliver_vc`: the links the CB-graph uses deliver a route (`deliverTable`);
* `orig_vc`, `orig_some`: `edge0_0`'s redistribution into BGP of its server subnet.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0
set_option maxRecDepth 100000

link_classes keep_vc : keepTable unfolding [down, P, PIn, Route.asPath, Route.communities,
  Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_none,
  Option.isSome_some, true_implies, false_implies, implies_true, Bool.true_eq_false,
  Bool.false_eq_true, eq_self_iff_true]

link_classes deliver_vc : deliverTable unfolding [down, P, Route.asPath, Route.communities,
  Option.map_some, Option.getD_some, Option.map_none, Option.getD_none, Option.isSome_none,
  Option.isSome_some, true_implies, false_implies, implies_true, Bool.true_eq_false,
  Bool.false_eq_true, eq_self_iff_true]

/-- `edge0_0`'s redistribution policy. -/
def redistPol : RoutingPolicy :=
  ((configAt snapshot 300).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!

set_option linter.unusedSimpArgs false in
/-- What `edge0_0` redistributes for the destination stays in its interface and is its own. -/
theorem orig_vc (p : BgpProcess) (mech : OriginMechanism) (x : Route)
    (hx : P .origin x) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 300) p redistPol mech x) True
      (fun o => ∀ z, o = some z → P .origin z ∧ z.bgp.map (·.receivedFrom) = some .self)
      (fun _ => True) := by
  obtain ⟨network, nextHop, protocol, admin, metric, tag, nonRouting, nonForwarding, recursive,
    spl, bgp, omt, ospf, generated, isisAttach⟩ := x
  simp only [P, Route.asPath, Route.communities, down] at hx hn ⊢
  subst hn
  route_vc [Bgp.redistribute, redistPol, Bgp.fromMainRib]

set_option linter.unusedSimpArgs false in
/-- `edge0_0` redistributes its connected server subnet. -/
theorem orig_some (p : BgpProcess) (x : Route) (hb : x.bgp = none) (hg : x.generated = false)
    (hp : x.protocol = .connected) (hn : x.network = FatTree.dst) :
    Triple (Bgp.redistribute (configAt snapshot 300) p redistPol .redistribute x) True
      (fun o => ∃ z, o = some z) (fun _ => False) := by
  obtain ⟨network, nextHop, protocol, admin, metric, tag, nonRouting, nonForwarding, recursive,
    spl, bgp, omt, ospf, generated, isisAttach⟩ := x
  simp only at hb hg hp hn
  subst hn hb hg hp
  route_vc_prepare [Bgp.redistribute, redistPol, Bgp.fromMainRib]
  all_goals (try simp only [Option.isSome_none, Bool.false_eq_true] at *)
  all_goals first | exact ⟨_, rfl⟩ | crush

end FatTree.Irregular.K20.Sol
